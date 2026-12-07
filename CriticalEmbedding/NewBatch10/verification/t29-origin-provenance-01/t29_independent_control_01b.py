"""One operator-invoked, content-bound read-only mapping or independent twelve-gate T29 round."""
import argparse
import collections
import datetime
import errno
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import select
import signal
import stat
import subprocess
import sys
import time
import traceback
import types

HERE = Path(__file__).resolve().parent
REC = HERE.parent
CTX = Path('/tmp/b10-native-overlay-03')
LAKE, REPO = CTX / 'lake', CTX / 'repo'
OLD_LAKE = Path('/tmp/b10-t28-lake-nrf7106s')
OLD_REPO = REC.parent / 'repo'
UNUSED = Path('/dev/shm/b10-native-recovery-02')
V1_SHA = 'd359e4ea234734341d1091f3874a1e18fa0d208bc9bf815a712e3e4e69ca7d10'
PLAN_SHA = '3a178ab5fd94d0962988dd7a2df6dbe2b3927579ce86b981afd4705e57268786'
SUPPLIER_SHA = '021156d15c1e73f02a55aaa630f4c10ca546a8ba27b0ae998a47966f9c4d82ad'
SUPPLY_RECEIPT_SHA = 'bc318a35c562abad6b3039a9464dc29160129bf598abe60679c55f00d082fc09'
SOURCE_POST_SHA = 'c77b5679e4063527e5a17ba901cedb7c8fbbcb7553bc1cfe115550ce147a8f40'
LAYER_SHA = 'ae50352da7969d4f267405cd6a801ae9d1c207af443da327651e078257f105f0'
FIX_SHA = '9bc43cfc2b42e78db09c8ef8329ae063285f3ce86ed641267452a82d74b01c2a'
FIX_POST_SHA = 'ba6fa916e122b57057fc32681b2be293908ed6ee16b28994128834462f523652'
FILTER_PATH = HERE/'overlay-child-syscall-filter-05.bpf'
FILTER_SHA = 'b757ee752c91b721fe53c6f2c5e1c48ec16b849501006fd35513100a52561aaa'
FIXTURE_SHA = '6d72f168e2ea2f6762ce63adcbfd6e2ed47e330e09fd7c255bc9b301b52a333c'
OLD_S1 = REC / 'combined-s1-01/receipt.json'
OLD_S1_SHA = 'af773a92b0ab9187562a9d4c62044b1af998573cdb17529535a983aec822ba1d'
F38 = REC / 't28-lake-freeze-02.json'
F38_SHA = '361ec7258b22ae10711d739a16a9ce4f9e0ec6f46dea89f4016a575629b736d4'
BWRAP = Path('/usr/bin/bwrap')
PYTHON = Path('/usr/bin/python3')
HERE_SCRIPT = Path(__file__).resolve()
KIT = HERE / 'isolated-source-cache-plan-02.json'
LAYER_PATH = HERE / 'overlay-lower-priority-audit-01.json'
SUPPLY_SCRIPT = HERE / 'prepare_overlay_context_03.py'
WORK_DIRS = [LAKE/'config', LAKE/'build', LAKE/'lake-artifact-cache', LAKE/'xdg-cache', CTX/'tmp']
stop_signals = []





def require(check, message):
    if not check:
        raise ValueError(message)


def git_id(data):
    return dict(bytes=len(data), git_sha=hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest(),
                sha256=hashlib.sha256(data).hexdigest())


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def read_fixed(path, sha):
    path = Path(path)
    require(path.is_absolute() and path.resolve(strict=True)==path, f'Unbound path: {path}')
    data = path.read_bytes()
    require(git_id(data)['sha256']==sha, f'Changed {path}')
    return data


def fsync_dir(p):
    fd=os.open(p,os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)


def write_json(path, value, replace=False):
    data=(json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode()
    where=path.with_suffix('.pending') if replace else path
    with where.open('wb' if replace else 'xb') as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
    if replace: os.replace(where,path)
    fsync_dir(path.parent)
    return dict(path=str(path), **git_id(data))


def evidence(ptr):
    p=Path(ptr['path'])
    require(p.is_relative_to(HERE), f'Unrelated receipt: {p}')
    return C.json_data(read_fixed(p,ptr['sha256']))


def req_values(d, wanted):
    for k,v in wanted.items():
        require(k in d and type(d[k]) is type(v) and d[k]==v,f'Wrong {k}: {d.get(k)!r}')


def check_anchor():
    require(not os.path.lexists(OLD_LAKE) and not os.path.lexists(UNUSED),'Another recovery context appeared')
    require((OLD_REPO/'.lake').is_symlink() and os.readlink(OLD_REPO/'.lake')==str(OLD_LAKE),
            'Old .lake link changed')
    read_fixed(OLD_S1,OLD_S1_SHA)


def load_reviewed():
    global V, C, P, B
    path=HERE/'rematerialize_cache_01.py'
    V=types.ModuleType('b10_reviewed_artifact_reader'); V.__file__=str(path)
    exec(compile(read_fixed(path,V1_SHA),str(path),'exec'),V.__dict__)
    P=V.reviewed('historical_s1_controls','run_post_t28_candidate_v3.py',V.POST_SHA)
    C=V.reviewed('historical_artifacts','prepare_post_t28_cache_candidate_v3.py',V.CACHE_SHA)
    B=P.base
    V.base=types.SimpleNamespace(**{key:getattr(B,key) for key in
        ('Round','LOCKS','LEAN_REV','BIN','ident','now','checked','GateFailure')}, PRIVATE=LAKE, REPO=REPO)
    V.post=P; V.cache=C


def stream_journal(cp,receipt,rows,context,terminal):
    path=Path(cp['journal']['path'])
    require(path==Path(receipt['path']).parent/'journal.jsonl.gz','Wrong gzip supply journal')
    compressed=read_fixed(path,cp['journal']['sha256'])
    require(git_id(compressed)==C.digest_fields(cp['journal']),'Gzip journal identity')
    raw=C.digest_fields(cp['journal_decompressed'])
    sh=hashlib.sha256(); gh=hashlib.sha1(f"blob {raw['bytes']}\0".encode()); n=0; cnt=collections.Counter(); last=None
    import io
    with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as f:
        for line in f:
            sh.update(line);gh.update(line);n+=len(line)
            last=C.json_data(line);cnt[last['event']]+=1
            if last['event']=='CONTEXT_LINK_VERIFIED':
                require(last['dest']=='repo/.lake' and last['payload']=='../lake','Context link journal')
    require(raw==dict(bytes=n,git_sha=gh.hexdigest(),sha256=sh.hexdigest()),'Expanded source journal')
    req_values(cnt,dict(SOURCE_VERIFIED=rows,DEST_VERIFIED=rows,CREATE_INTENT=rows+context,TERMINAL=1))
    require(cnt['CONTEXT_LINK_VERIFIED']==context and not cnt['ERROR'] and last and last['event']=='TERMINAL'
            and last['state']==terminal and last['exit_code']==0,
            'Nonterminal source supply')


def read_base_inputs():
    global spec, layers, facets, pins, order, fixes, plan
    spec=C.json_data(read_fixed(args.spec,args.spec_sha256))
    req_values(spec,dict(bwrap_sha256='573236e5328ac2ebb08f59ae3a9805b4f8d12bdef14be8af4450d5463294985f',
                         layers_sha256=LAYER_SHA))
    require(all(type(spec.get(k)) is int and spec[k]>0 for k in ('timeout_seconds','wrapper_timeout_seconds')),
            'Positive command and outer time limits required')
    require(all(type(spec['budgets'].get(k)) is int and spec['budgets'][k]>0 for k in
                ('cow_bytes','rss_bytes','log_bytes','cow_inodes','log_inodes')),'Positive resource budgets required')
    require(len(read_fixed(FILTER_PATH,FILTER_SHA))==96,'Protected child filter')
    read_fixed(HERE/'owned-overlay-safety-probe-05.json',FIXTURE_SHA)
    read_fixed(HERE_SCRIPT,spec['driver_sha256'])
    read_fixed(SUPPLY_SCRIPT,SUPPLIER_SHA)
    for path,digest in [(BWRAP,spec['bwrap_sha256']), (V.FREEZE,V.FREEZE_SHA),(F38,F38_SHA),
                        (V.OFFICIAL,V.OFFICIAL_SHA),(REC/'run_t28_combined.py',V.BASE_SHA)]:
        read_fixed(path,digest)
    require(args.spec.is_relative_to(HERE),'Control spec must be external durable evidence')
    check_anchor()
    plan=C.json_data(read_fixed(KIT,PLAN_SHA)); pins=plan['pins']
    require(len(pins)==10,'Pin count')
    require(spec['supply']['sha256']==SUPPLY_RECEIPT_SHA and spec['source_post']['sha256']==SOURCE_POST_SHA and
            spec['layers_sha256']==LAYER_SHA,'Different source supplies or layer audit')
    cp=evidence(spec['supply'])
    req_values(cp,dict(schema='b10.overlay-source-supply.v3',state='VERIFIED_OVERLAY_SOURCE_ONLY',
                requested_apply=True,applied=True,private_created=True,native=False,mount=False,lock=False,
                target=str(CTX),exit_code=0,source_verified=15935,dest_created=15936,dest_verified=15936,
                package_regular_verified=14432,package_symlink_verified=1,project_regular_verified=1502,
                context_symlink_verified=1,logical_bytes_verified=194338745,cache_files_copied=0,build_outputs_supplied=0))
    require(cp['mapped_inputs']['matching_mapped_identities']==93 and cp['mapped_inputs']['source_trees']==plan['historical_trees']
            and cp['mapped_inputs']['detached_package_heads']==pins,'Real relocated-source evidence')
    stream_journal(cp,spec['supply'],15935,1,'VERIFIED_OVERLAY_SOURCE_ONLY')
    src_post=evidence(spec['source_post'])
    req_values(src_post,dict(decision='PASS_ACTUAL_SOURCE_ONLY_OVERLAY_CONTEXT',mapped_paths=93,
                             actual_heads=10,cache_files_supplied=0,native_by_reviewer=0))
    require(src_post['copy_receipt']==dict(bytes=43974,git_sha='1091c76ee6cb900d505d869304aa3b83b34f371e',
                                          sha256=SUPPLY_RECEIPT_SHA),'Actual source post binding')
    layers=C.json_data(read_fixed(LAYER_PATH,spec['layers_sha256']))
    facets=[C.json_data(row) for row in gzip.decompress(read_fixed(V.FACETS,V.FACET_SHA)).splitlines()]
    require(len(facets)==46867,'Facet count')
    order={}
    for pkg,record in layers['packages'].items():
        require(pkg in pins,'Foreign package')
        ix=record['best_order_high_to_low']; roots=record['roots_high_to_low_by_index']
        require(sorted(map(str,ix))==sorted(roots),'Incomplete layer order')
        order[pkg]=[Path(roots[str(i)]) for i in ix]
        for p in order[pkg]:
            require(p.is_absolute() and p.resolve(strict=True)==p and p.is_dir() and not p.is_relative_to(CTX),p)
    require(set(order)=={row[1] for row in facets if row[9] is not None},'Unexpected package layer set')
    fixes={}
    for pkg,rel,k,why,alt,n,g,s,mode in layers['exact_file_exceptions']:
        path=Path(rel)
        require(pkg in order and not path.is_absolute() and '..' not in path.parts and (pkg,rel) not in fixes,rel)
        fixes[pkg,rel]=(n,g,s,mode)
    for pkg in order:
        fix=CTX/'overlays'/pkg/'fix'
        expected={rel:data for (k,rel),data in fixes.items() if k==pkg}
        if not expected:
            require(not os.path.lexists(fix) or (fix.resolve(strict=True)==fix and fix.is_dir() and not any(fix.iterdir())),fix)
            continue
        require(fix.resolve(strict=True)==fix and fix.is_dir(),fix)
        found={}
        for root,dirs,files in os.walk(fix,onerror=lambda e:(_ for _ in ()).throw(e)):
            for name in dirs:
                child=Path(root)/name;require(child.resolve(strict=True)==child and child.is_dir(),child)
            for name in files:
                child=Path(root)/name;raw,_,st=C.read(child); ident=git_id(raw)
                require(st[7]==1 and st[6]==os.geteuid(),'Shared exception')
                found[child.relative_to(fix).as_posix()]=(ident['bytes'],ident['git_sha'],ident['sha256'],oct(stat.S_IMODE(st[5])))
        require(found==expected, f'Exception files for {pkg}')
    if fixes:
        require(spec['fix_receipt']['sha256']==FIX_SHA and spec['fix_post']['sha256']==FIX_POST_SHA,
                'Different fix supply or independent post')
        fix_receipt=evidence(spec['fix_receipt'])
        req_values(fix_receipt,dict(schema='b10.overlay-fix-supply.v3',state='VERIFIED_OVERLAY_FIX_ONLY',exit_code=0,
                  requested_apply=True,applied=True,private_created=True,native=False,mount=False,lock=False,
                  target=str(CTX/'overlays/mathlib/fix'),source_verified=55,dest_created=55,dest_verified=55,
                  logical_bytes_verified=2840143))
        require(fix_receipt['inputs']['priority_audit']['sha256']==LAYER_SHA and
                fix_receipt['inputs']['source_receipt']['sha256']==SUPPLY_RECEIPT_SHA and
                fix_receipt['inputs']['source_independent']['sha256']==SOURCE_POST_SHA and
                fix_receipt['inputs']['facets']['sha256']==V.FACET_SHA,'Fix input bindings')
        require(len(fixes)==55 and sum(v[0] for v in fixes.values())==layers['exceptions_total_bytes']==2840143,
                'Fix exception counts')
        stream_journal(fix_receipt,spec['fix_receipt'],55,0,'VERIFIED_OVERLAY_FIX_ONLY')
        fix_review=evidence(spec['fix_post'])
        require(fix_review['fix_receipt']['sha256']==spec['fix_receipt']['sha256'] and
                fix_review['decision']=='PASS_ACTUAL_OVERLAY_FIX_ONLY','Independent fix post required')


def relocated(p):
    if p.is_relative_to(OLD_REPO):return REPO/p.relative_to(OLD_REPO)
    if p.is_relative_to(OLD_LAKE):return LAKE/p.relative_to(OLD_LAKE)
    return p


def read_sources():
    check_anchor()
    require(CTX.resolve(strict=True)==CTX and CTX.stat().st_uid==os.geteuid() and
            stat.S_IMODE(CTX.stat().st_mode)==0o700 and os.readlink(REPO/'.lake')=='../lake' and
            (REPO/'.lake').resolve(strict=True)==LAKE,'Isolated source context')
    hist=C.json_data(read_fixed(V.FREEZE,V.FREEZE_SHA)); orig=C.json_data(read_fixed(F38,F38_SHA))
    mapped={}
    for k,d in [('38',orig),('93',hist)]:
        require(len(d['files'])==int(k),k)
        rows=[]
        for raw,item in d['files'].items():
            old=Path(raw); new=relocated(old); has=os.path.lexists(old)
            if has: require(git_id(C.read(old,aliases=True)[0])==item,old)
            else:require(old.is_relative_to(OLD_LAKE) or old.is_relative_to(OLD_REPO/'.lake'),old)
            real=LAKE/new.relative_to(REPO/'.lake') if new.is_relative_to(REPO/'.lake') else new
            require(new.resolve(strict=True)==real and git_id(C.read(new,aliases=True)[0])==item,new)
            rows.append([str(old),has,str(new),item])
        mapped[k]=rows
    pkg={k:LAKE/'packages'/k for k in pins}
    req_values({k:C.head(p)for k,p in pkg.items()},pins)
    require({e['name']:e['rev']for e in C.json_data((REPO/'lake-manifest.json').read_bytes())['packages']}==pins,
            'Mapped manifest')
    effective_project=known_source_trees()
    trees={k:P.source_tree(p) for k,p in pkg.items()}
    trees['project']=P.source_tree(OLD_REPO)
    require(trees==plan['historical_trees']==hist['source_trees'],'inherited project/package source drift')
    dpaths=[relocated(Path(a))for a in C.json_data(read_fixed(REC/'lean-path-private.json',B.PATH_SHA))]
    require(len(dpaths)==len(set(dpaths))==8 and all(p.is_dir() and p.resolve(strict=True)==p for p in dpaths),
            'One or more mapped search roots absent')
    dpaths.append(buildpoint('globalEmbedding')/'lib/lean')
    require(dpaths[-1].resolve(strict=True)==dpaths[-1] and dpaths[-1].is_dir(),'actual globalEmbedding library root')
    return dict(mapped=mapped,heads=pins,trees=trees,effective_project=effective_project,actual_direct_roots=list(map(str,dpaths)),lake_LEAN_PATH=None)


def buildpoint(k):return LAKE/'packages'/k/'.lake/build'


def mount_table():
    result={};by_id={}
    for line in Path('/proc/self/mountinfo').read_text().splitlines():
        left,right=line.split(' - ',1); words=left.split(); tail=right.split()
        # All requested paths in this contract are free of whitespace and backslash escapes.
        path=Path(words[4]);entry=(set(words[5].split(',')),tail[0],line,set(tail[2].split(',')))
        result[path]=entry;by_id[int(words[0])]=(path,entry)
    return result,by_id


def relevant_files(run, tag, allow_changes=False):
    changed=[]; count=total=0; aggregate=hashlib.sha256()
    for stage,k,rel,mod,orig,n,g,s,mode,selected,status in facets:
        if selected is None:continue
        p=buildpoint(k)/rel
        raw,_,st=C.read(p)
        wanted=dict(bytes=n,git_sha=g,sha256=s); found=git_id(raw);actual_mode=oct(stat.S_IMODE(st[5]))
        count+=1;total+=n
        if found!=wanted or int(mode,8)!=int(actual_mode,8):
            upper=TCTX/'overlays'/k/'upper'/rel
            require(allow_changes and upper.resolve(strict=True)==upper and upper.is_file() and
                    git_id(C.read(upper)[0])==found and stat.S_IMODE(upper.lstat().st_mode)==int(actual_mode,8),
                    f'Unexplained content or mode change at {p}')
            changed.append([k,rel,wanted,found,mode,actual_mode])
        aggregate.update(f'{k}\t{rel}\t{found["bytes"]}\t{found["git_sha"]}\t{found["sha256"]}\t{actual_mode}\n'.encode())
    require((count,total)==(46642,2694676830),'Merged census')
    return dict(files=count,bytes_expected=total,ordered_identity_sha256=aggregate.hexdigest(),changes=changed)


def walk_outputs(live=False):
    for label,root in output_roots().items():
        require(root.is_dir() and root.resolve(strict=True)==root,root)
        stack=[root]
        while stack:
            parent=stack.pop()
            try:entries=sorted(parent.iterdir(),key=lambda x:x.name)
            except FileNotFoundError:
                if live:continue
                raise
            for p in entries:
                try:st=p.lstat()
                except FileNotFoundError:
                    if live:continue
                    raise
                if stat.S_ISDIR(st.st_mode):stack.append(p)
                yield label,p.relative_to(root).as_posix(),p,st


def soft_output_size():
    items=logical=allocated=0
    for label,rel,p,st in walk_outputs(live=True):
        items+=1
        if stat.S_ISREG(st.st_mode):logical+=st.st_size
        allocated+=st.st_blocks*512
    return dict(entries=items,regular_logical_bytes=logical,allocated_bytes=allocated)


def kernel_work_observations(*,details):
    """Count visible kernel scratch blocks without following links or opening data files."""
    roots={};allocated=0
    flags=os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW|os.O_CLOEXEC
    for pkg in sorted(order):
        work=TCTX/'overlays'/pkg/'work'
        require(work.resolve(strict=True)==work,work)
        seen=collections.Counter();limits=[];rows=[];blocks=0
        def visit(parent,name,rel):
            nonlocal blocks
            try:st=os.stat(name,dir_fd=parent,follow_symlinks=False)
            except FileNotFoundError:
                if rel=='.':raise
                limits.append([rel,'vanished_before_stat']);return
            entry=dict(rel=rel,mode=oct(st.st_mode),uid=st.st_uid,gid=st.st_gid,nlink=st.st_nlink,
                       size=st.st_size,blocks=st.st_blocks,dev=st.st_dev,ino=st.st_ino)
            if details:rows.append(entry)
            seen[oct(stat.S_IFMT(st.st_mode))]+=1;blocks+=st.st_blocks
            if not stat.S_ISDIR(st.st_mode):return
            try:fd=os.open(name,flags,dir_fd=parent)
            except PermissionError:
                limits.append([rel,'directory_access_denied']);return
            except OSError as exc:
                if rel=='.' or exc.errno not in (errno.ENOENT,errno.ENOTDIR,errno.ELOOP,errno.ESTALE):raise
                limits.append([rel,'directory_changed_before_open',exc.errno]);return
            try:
                current=os.fstat(fd)
                if (current.st_dev,current.st_ino)!=(st.st_dev,st.st_ino):
                    limits.append([rel,'directory_replaced_before_open']);return
                try:names=sorted(os.listdir(fd))
                except PermissionError:
                    limits.append([rel,'directory_list_denied']);return
                for child in names:visit(fd,child,child if rel=='.' else rel+'/'+child)
            finally:os.close(fd)
        visit(None,os.fspath(work),'.')
        record=dict(path=str(work),visible_by_file_type=dict(seen),visible_allocated_bytes=blocks*512,
                    inaccessible_or_racing=limits)
        if details:record['visible_metadata']=rows
        roots[pkg]=record;allocated+=blocks*512
    return dict(roots=roots,visible_allocated_bytes=allocated,
                complete_visible_walk=all(not item['inaccessible_or_racing'] for item in roots.values()))

def enumerate_outputs(out):
    dest=out/'upper-project-inventory.jsonl.gz'; counts=collections.Counter();canonical=hashlib.sha256()
    logical=allocated=0
    with dest.open('xb') as disk:
        with gzip.GzipFile(filename='',mode='wb',fileobj=disk,mtime=0) as gz:
            for label,rel,p,st in walk_outputs():
                mode=st.st_mode
                kind=('regular' if stat.S_ISREG(mode) else 'directory' if stat.S_ISDIR(mode) else
                      'symlink' if stat.S_ISLNK(mode) else 'whiteout' if stat.S_ISCHR(mode) and st.st_rdev==0
                      else 'special')
                counts[kind]+=1;allocated+=st.st_blocks*512
                rec=dict(root=label,rel=rel,kind=kind,mode=oct(stat.S_IMODE(mode)),uid=st.st_uid,gid=st.st_gid,
                         nlink=st.st_nlink,size=st.st_size)
                require(st.st_uid==os.geteuid(),f'Unowned output {p}')
                if kind=='regular':
                    rec['identity']=git_id(C.read(p)[0]);logical+=st.st_size
                elif kind=='symlink':rec['target']=os.readlink(p)
                elif kind in ('whiteout','special'):rec['rdev']=st.st_rdev
                attrs={}
                for name in sorted(os.listxattr(p,follow_symlinks=False)):
                    attrs[name]=git_id(os.getxattr(p,name,follow_symlinks=False))
                rec['xattrs']=attrs
                canonical.update(json.dumps(rec,sort_keys=True,separators=(',',':')).encode()+b'\n')
                rec.update(dev=st.st_dev,ino=st.st_ino,mtime_ns=st.st_mtime_ns,ctime_ns=st.st_ctime_ns,blocks=st.st_blocks)
                gz.write(json.dumps(rec,sort_keys=True,separators=(',',':')).encode()+b'\n')
        disk.flush();os.fsync(disk.fileno())
    return dict(file=dict(path=str(dest),**git_id(dest.read_bytes())),roots={k:str(v)for k,v in output_roots().items()},
                canonical_sha256=canonical.hexdigest(),counts=dict(counts),regular_logical_bytes=logical,
                allocated_bytes=allocated)


def proc_children(parent):
    todo=[parent];seen=set()
    while todo:
        p=todo.pop()
        if p in seen:continue
        seen.add(p)
        try:
            for t in Path(f'/proc/{p}/task').iterdir():
                todo.extend(map(int,(t/'children').read_text().split()))
        except (FileNotFoundError,ProcessLookupError):pass
    return seen


def pidfd_for_children(wrapper_pid,ready):
    scope=ready['namespace'];require(scope!=os.readlink('/proc/self/ns/pid'),'Expected private PID namespace')
    owned={}
    try:
        for p in proc_children(wrapper_pid):
            try:
                if os.readlink(f'/proc/{p}/ns/pid')!=scope:continue
                fields=dict(s.split(':',1)for s in Path(f'/proc/{p}/status').read_text().splitlines()if ':' in s)
                inner=int(fields['NSpid'].split()[-1])
                if inner==1 or inner==ready['worker_pid']:
                    require(inner not in owned,'Duplicate child identity in namespace')
                    fd=os.pidfd_open(p)
                    owned[inner]=[p,fd]
                    require(os.readlink(f'/proc/{p}/ns/pid')==scope and p in proc_children(wrapper_pid),'Child changed')
            except (FileNotFoundError,ProcessLookupError):continue
        require(set(owned)=={1,ready['worker_pid']} and ready['worker_pid']>1,'Cannot bind wrapper PID1/worker')
        signal.pidfd_send_signal(owned[1][1],0)
        return owned
    except BaseException:
        for p,fd in owned.values():os.close(fd)
        raise


def exited(fd):
    poll=select.poll();poll.register(fd,select.POLLIN);return bool(poll.poll(0))


def quiesce(owned,proc):
    errors=[]
    try:
        if 1 in owned and not exited(owned[1][1]):
            try:signal.pidfd_send_signal(owned[1][1],signal.SIGKILL)
            except ProcessLookupError:pass
            except OSError as e:errors.append(repr(e))
    finally:
        if proc is not None and proc.poll() is None:
            try:os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            except OSError as e:errors.append(repr(e))
        if proc is not None:proc.wait()
    if 1 in owned:
        poll=select.poll();poll.register(owned[1][1],select.POLLIN)
        poll.poll()
    require(not errors,'Termination syscall error: '+str(errors))


def capacity():
    req=spec['budgets']
    keys=['cow_bytes','rss_bytes','log_bytes','cow_inodes','log_inodes']
    require(all(type(req.get(k)) is int and req[k]>0 for k in keys), 'Provide positive estimated resource budgets')
    def fs(p):
        s=os.statvfs(p)
        return dict(device=os.stat(p).st_dev,available=s.f_bavail*s.f_frsize,inodes=s.f_favail)
    avail=int(next(l.split()[1]for l in Path('/proc/meminfo').read_text().splitlines()if l.startswith('MemAvailable:')))*1024
    cg=Path('/sys/fs/cgroup');effective=avail;limits={}
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if not line.startswith('0::'):continue
        loc=cg/Path(line[3:]).relative_to('/')
        if not loc.is_dir() or not loc.resolve().is_relative_to(cg):loc=cg
        while loc==cg or loc.is_relative_to(cg):
            if (loc/'memory.max').is_file() and (loc/'memory.current').is_file():
                mx=(loc/'memory.max').read_text().strip();cur=int((loc/'memory.current').read_text())
                limits[str(loc)]=[mx,cur]
                if mx!='max':effective=min(effective,max(0,int(mx)-cur))
            if loc==cg:break
            loc=loc.parent
    tmp=fs(TCTX);logs=fs(HERE)
    require(tmp['device']==os.stat(CTX).st_dev,'isolated outputs must use the sampled filesystem')
    return dict(utc=now(),tmp=tmp,evidence=logs,mem_available=avail,cgroup=limits,effective=effective,
           budgets=req,admissible=(tmp['available']>=req['cow_bytes'] and tmp['inodes']>=req['cow_inodes'] and
           effective>=req['cow_bytes']+req['rss_bytes'] and logs['available']>=req['log_bytes'] and logs['inodes']>=req['log_inodes']))


def native_env():
    # Sanitize ambient build or shell selectors. Package configuration, source and Git metadata stay read-only.
    env=dict(PATH=str(B.BIN)+':/usr/bin:/bin',TMPDIR=str(CTX/'tmp'),
       LEAN_NUM_THREADS='1',LEAN_SYSROOT=str(B.BIN.parent),LEAN=str(B.BIN/'lean'),LAKE=str(B.BIN/'lake'),
       LAKE_CACHE_DIR=str(LAKE/'lake-artifact-cache'),LAKE_RESTORE_ARTIFACTS='true',XDG_CACHE_HOME=str(LAKE/'xdg-cache'),
       GIT_OPTIONAL_LOCKS='0',GIT_NO_LAZY_FETCH='1',GIT_TERMINAL_PROMPT='0',GIT_ALLOW_PROTOCOL='file',LC_ALL='C.UTF-8')
    if 'HOME' in os.environ:env['HOME']=os.environ['HOME']
    return env


def abort_worker(out,state,error):
    try:
        (out/'abort').touch(exist_ok=True)
        state.update(state='ABORTED_AWAIT_RO_DIAGNOSTIC',native_started=any(c['started']for c in state['commands']),
                     error=repr(error),finished_utc=now())
        write_json(out/'state.json',state,True)
    finally:
        os._exit(125)


def underlying_inputs():
    """Re-read the selected donors, independent of overlay/copy-up, including signed modes."""
    agg=hashlib.sha256();count=total=0
    for _,pkg,rel,_,_,n,g,s,mode,donor,_ in facets:
        if donor is None:continue
        p=Path(donor);raw,real,st=C.read(p,aliases=True)
        require(git_id(raw)==dict(bytes=n,git_sha=g,sha256=s) and stat.S_IMODE(st[5])==int(mode,8),
                f'Donor changed: {real}')
        agg.update(f'{pkg}\t{rel}\t{real}\t{n}\t{g}\t{s}\t{mode}\n'.encode())
        count+=1;total+=n
    require((count,total)==(46642,2694676830),'Donor census')
    return dict(files=count,bytes=total,ordered_hash=agg.hexdigest())


def seccomp_count():
    s=dict(line.split(':',1) for line in Path('/proc/self/status').read_text().splitlines() if ':' in line)
    return int(s['Seccomp_filters']),int(s['CapEff'].strip(),16)


def hold_original_locks(fds,receipt,save):
    for path,pin in B.LOCKS.items():
        fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
        rec=dict(path=str(path),attempted_utc=now(),acquired=False)
        fds.append((fd,rec));receipt['locks'].append(rec)
        st=os.fstat(fd);rec.update(device=st.st_dev,inode=st.st_ino)
        require(stat.S_ISREG(st.st_mode) and (st.st_dev,st.st_ino)==pin,'Original lock identity')
        save()
        try:fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            rec.update(busy_utc=now());save()
            raise V.Busy(str(path))
        rec.update(acquired=True,acquired_utc=now());save()


def check_fds(fds):
    require(len(fds)==2 and all(r['acquired'] for _,r in fds),'Both original descriptors required')
    for fd,r in fds:
        p=Path(r['path']);st=p.lstat();f=os.fstat(fd)
        require(stat.S_ISREG(st.st_mode) and (st.st_dev,st.st_ino)==(f.st_dev,f.st_ino)==B.LOCKS[p],
                'Original lock fd or name changed')


# Independent T29 records and source panel. This controller has no S1 predecessor.
TCTX = Path('/tmp/b10-t29-validation-01')
ADD = Path('/tmp/b10-t29-inputs-01')
H = TCTX / 'H'
A, I = TCTX/'A', TCTX/'I'
NB = Path('CriticalEmbedding/NewBatch10')
NAME = 'CriticalEmbedding.NewBatch10.volume_image_eq_zero_of_iteratedFDeriv_eq_zero'
PRIV = ['_private.T29PrivateAudit.0.t29FlatGradientAudit','_private.T29PrivateAudit.0.t29FlatHessianAudit']
PFILES = ['FlatJetImage','FlatJetImageChecks']
STEPS = ['lean-version','lake-version','author-producer','author-consumer','independent-producer','independent-consumer',
         'independent-public','independent-private','explicit-new-module','default-root','fresh-public','fresh-private']
SNAP_SHA='a92cbb7caa4bdb439459e574b45b49326a893bdf9ebcc5c9ba424e968e54df19'
EFFECTIVE_SHA='fb6980b4139702660e9a3400adb4c37977e894895679532f038e2dfbea3474b0'
INVENTORY_SHA='ec56e2ec8148933b3303fcd09ef536b6e740062ed827d8635745053716405829'
SELECTED_SHA='de35d64d2bbd6ada0063b9496806359d6a30b614fe68c534c7e0bfc7219c17bb'
SELECTED_POST_SHA='d153adb07fe01568a4fca3ae1304c665d1de25cb3f67b54d84d67fde8415aea5'
CONTROL_PLAN_SHA='c4e84e859d2b3542dea2fdc1bd03a60a5e4ef8d23a47c4c32a2712d686e46e1b'
BASE_PRE='3f1ca3e90d91131a0f4f29a3004b4c85e4a69bf833145cb50fa049abf7cd6edf'
BASE_PRE_AUDIT='02d1cd0bd38f4073997983753e2575416fce51c1d28be4930b916ed4079c195e'
SOURCE_PANEL=REPO/NB
def read_inputs():
    global S, rows682, inventory46
    read_base_inputs()
    require(HERE_SCRIPT==HERE/'t29_independent_control_01b.py','wrong origin-audit revision')
    read_fixed(HERE/'t29_independent_control_01a.py','935e5fff293c500edd2abdb9c4ad525c26c1e03945da10dc549570d34344737a')
    require(spec['protocol']=='independent-t29-v1' and 'S1_parent' not in spec,'independent scope')
    for label,path,sha in [
        ('plan','t29-independent-validation-plan-01.md',CONTROL_PLAN_SHA),
        ('effective','t29-independent-effective-682-01.tsv',EFFECTIVE_SHA),
        ('inventory','t29-46-external-donor-reuse-01.json',INVENTORY_SHA),
        ('selection','t29-selected-apply-01/receipt.json',SELECTED_SHA),
        ('selection_post','t29-selected-01-independent-actual-post.json',SELECTED_POST_SHA),
        ('old_pre','overlay-freeze-02/receipt.json',BASE_PRE),
        ('old_pre_ind','overlay-prebuild-03b-independent-bound.json',BASE_PRE_AUDIT)]:
        read_fixed(HERE/path,sha)
    source=HERE/'prepare_t29_snapshot_01a.py'
    S=types.ModuleType('t29_snapshot');S.__file__=str(source)
    exec(compile(read_fixed(source,SNAP_SHA),str(source),'exec'),S.__dict__)
    require(S.ROOT==TCTX and S.MODULE_DIR==NB,'wrong snapshot')
    require(spec['snapshot']['sha256']=='ad3673c5e542b53c60edfde36aafe031d72483c66b31a00517bc612f5e2be077' and
            spec['snapshot_post']['sha256']=='f0e0963d4ece9f88c2011337d271824c476d217d6b7d7c0d640b4589e5c6e34d','unbound snapshot receipts')
    actual=evidence(spec['snapshot']); review=evidence(spec['snapshot_post'])
    req_values(actual,dict(schema='B10.T29.source-snapshot.v1',state='VERIFIED_T29_SOURCE_ONLY',target=str(TCTX),
                    requested_apply=True,applied=True,root_created=True,created=6,verified=6,exit_code=0,native=False,mount=False))
    require(actual['driver']['sha256']==SNAP_SHA and len(actual['files'])==6 and not actual['locks'],'invalid snapshot')
    req_values(review,dict(decision='PASS_ACTUAL_T29_SOURCE_SNAPSHOT',snapshot_receipt_sha256=spec['snapshot']['sha256'],
                           source_files=6,source_bytes=14365,target=str(TCTX)))
    require(S.validate_sources(include_outputs=True)==actual['files'],'actual source snapshot differs')
    require(sorted(p.name for p in TCTX.iterdir())==sorted(['panel','H','A','I','project','overlays']),TCTX)
    for path in [TCTX,*[TCTX/x for x in S.expected_dirs() if x!=Path('.')]]:
        require(path.resolve(strict=True)==path and path.is_dir() and path.stat().st_uid==os.geteuid()
                and stat.S_IMODE(path.stat().st_mode)==0o700,path)
    inv=C.json_data(read_fixed(HERE/'t29-46-external-donor-reuse-01.json',INVENTORY_SHA))
    inventory46={r['module']:r for r in inv['modules']};require(len(inventory46)==46,'module inventory')
    raw=read_fixed(HERE/'t29-independent-effective-682-01.tsv',EFFECTIVE_SHA).decode().splitlines()
    rows682=[x.split('\t') for x in raw[1:]]
    require(len(rows682)==682 and all(len(x)==12 for x in rows682),'effective manifest')
    supply=C.json_data(read_fixed(HERE/'t29-selected-apply-01/receipt.json',SELECTED_SHA))
    req_values(supply,dict(state='VERIFIED_T29_SELECTED_FILES_ONLY',applied=True,target=str(ADD),exit_code=0,
                           dest_verified=294,dest_created=294,logical_bytes_verified=15915236,native=False,mount=False))
    sub=C.json_data(read_fixed(HERE/'t29-selected-01-independent-actual-post.json',SELECTED_POST_SHA))
    req_values(sub,dict(decision='PASS_ACTUAL_T29_SELECTED_FILE_SUPPLY',apply_receipt_sha256=SELECTED_SHA,
                        effective_manifest_sha256=EFFECTIVE_SHA,actual_target_files=294,actual_target_bytes=15915236))
    require(ADD.resolve(strict=True)==ADD and set(p.name for p in ADD.iterdir())=={'globalEmbedding','mathlib'},ADD)
    require(all(v>0 for v in (spec['timeout_seconds'],spec['wrapper_timeout_seconds'],spec['strict_timeout_seconds'])),'timeouts')
def binding():
    return dict(driver_sha256=spec['driver_sha256'],origin_revision='01b',protocol='independent-t29-v1',source_context=str(CTX),
                new_context=str(TCTX),base_pre=BASE_PRE,base_pre_independent=BASE_PRE_AUDIT,source=spec['supply'],
                source_post=spec['source_post'],fix=spec['fix_receipt'],fix_post=spec['fix_post'],
                priority=LAYER_SHA,base_inventory=V.FACET_SHA,old_receipt=OLD_S1_SHA,facet_inventory_sha256=V.FACET_SHA,
                overlay_driver03b='dc7934ae34571675322f1f98aa1dbd0cea22adadd8b1568418ce39f1d3862b3c',
                t29_plan=CONTROL_PLAN_SHA,selection=SELECTED_SHA,selection_post=SELECTED_POST_SHA,
                t29_effective=EFFECTIVE_SHA,t29_sources=spec['snapshot'],t29_sources_post=spec['snapshot_post'],
                seccomp=FILTER_SHA,fixture=FIXTURE_SHA,bwrap=spec['bwrap_sha256'],historical_names=107)
def known_source_trees():
    expected={s[0]:s[3] for s in plan['project_rows']}
    require(len(expected)==1502,'base project source count')
    originals=expected.copy()
    for name,k in zip(PFILES,['P','Q']):expected[(NB/(name+'.lean')).as_posix()]=S.SOURCES[k][2]
    require(len(expected)==1504,'expected two added project files')
    seen={};dig=hashlib.sha256();olddig=hashlib.sha256()
    def fail(e):raise e
    for parent,dirs,files in os.walk(REPO,topdown=True,onerror=fail,followlinks=False):
        dirs[:]=sorted(d for d in dirs if d not in {'.git','.lake'})
        require(all(not (Path(parent)/n).is_symlink() for n in dirs),parent)
        for f in sorted(files):
            if not(f.endswith('.lean') or f in {'lakefile.toml','lake-manifest.json','lean-toolchain'}):continue
            p=Path(parent)/f;rel=p.relative_to(REPO).as_posix()
            require(p.resolve(strict=True)==p and rel in expected,p)
            h=hashlib.sha256(C.read(p)[0]).hexdigest();require(h==expected[rel],p);seen[rel]=h
            item=rel.encode()+b'\0'+h.encode()+b'\n';dig.update(item)
            if rel in originals:olddig.update(item)
    require(seen==expected and dict(count=1502,sha256=olddig.hexdigest())==plan['historical_trees']['project'],'project baseline')
    return dict(count=1504,sha256=dig.hexdigest(),retained=1502,registered_additions=2)
def project_binds():
    return {**{TCTX/'project'/k:dst for k,dst in [('build',LAKE/'build'),('config',LAKE/'config'),
                    ('cache',LAKE/'lake-artifact-cache'),('xdg',LAKE/'xdg-cache'),('tmp',CTX/'tmp')]},
            TCTX/'project/cli':buildpoint('Cli')}
def output_roots():
    return {**{'upper/'+k:TCTX/'overlays'/k/'upper' for k in sorted(order)},
            **{'project/'+p.name:p for p in project_binds()},'direct/A':A,'direct/I':I}
def mount_argv(mode,run,request,filter_fd):
    if mode in ('freeze','native'):
        # The host sees the unopened kernel workdirs. Any extra directory or file invalidates a fresh round.
        S.validate_sources(include_outputs=False)
        for rel in S.EMPTY:
            leaf=TCTX/rel
            require(leaf.is_dir() and not any(leaf.iterdir()),('pre-mount output not empty',leaf))
    rw=mode=='native';cmd=[str(BWRAP),'--unshare-user','--unshare-pid','--ro-bind','/','/','--proc','/proc']
    for src,dst in project_binds().items(): cmd+=['--bind' if rw else '--ro-bind',str(src),str(dst)]
    require(not any(os.path.lexists(SOURCE_PANEL/(n+'.lean')) for n in PFILES),'canonical appeared in inherited physical project')
    cmd+=['--overlay-src',str(SOURCE_PANEL),'--overlay-src',str(TCTX/'panel'),'--ro-overlay',str(SOURCE_PANEL)]
    if rw:
        for p in (A,I):cmd+=['--bind',str(p),str(p)]
    for k in sorted(order):
        top=TCTX/'overlays'/k/'upper'; work=TCTX/'overlays'/k/'work';dst=buildpoint(k)
        require(top.stat().st_dev==work.stat().st_dev and dst.resolve(strict=True)==dst and dst.is_dir(),dst)
        lowers=list(reversed(order[k]))
        if any(a==k for a,_ in fixes):lowers.append(CTX/'overlays'/k/'fix')
        if k in ('mathlib','globalEmbedding'):lowers.append(ADD/k)
        if rw:
            require(not any(top.iterdir()) and not any(work.iterdir()),'used native generation: '+k)
            for p in (top,work):cmd+=['--bind',str(p),str(p)]
        else:lowers.append(top)
        for p in lowers:cmd+=['--overlay-src',str(p)]
        cmd+=['--overlay',str(top),str(work),str(dst)] if rw else ['--ro-overlay',str(dst)]
    cmd+=['--bind',str(run/'worker'),str(run/'worker'),'--die-with-parent','--disable-userns','--chdir',str(REPO),
          '--seccomp',str(filter_fd),'--',str(PYTHON),'-B',str(HERE_SCRIPT),'inner',str(request),args.request_sha]
    return cmd
def mount_checks(mode,run):
    rw=mode=='native';_,by_id=mount_table();out={}
    def expect(p,writable=False,exact=False,overlay=False):
        fd=os.open(p,os.O_PATH|os.O_DIRECTORY|os.O_NOFOLLOW)
        try:
            fields=dict(l.split(':',1) for l in Path('/proc/self/fdinfo/'+str(fd)).read_text().splitlines() if ':' in l)
            mounted,(vfs,typ,row,superopts)=by_id[int(fields['mnt_id'])]
            require(p.is_relative_to(mounted) and (not exact or p==mounted),('mount point',p,mounted))
            require(not overlay or typ=='overlay',(p,typ)); rd=bool(os.fstatvfs(fd).f_flag & os.ST_RDONLY)
            require((not rd and 'rw'in vfs and 'rw'in superopts) if writable else (rd and ('ro'in vfs or 'ro'in superopts)),(p,row))
            out[str(p)]=row
        finally:os.close(fd)
    for p in [REPO,OLD_REPO,LAKE/'packages',HERE,OLD_S1.parent,Path('/'),B.BIN,ADD,TCTX/'panel',H,
              *set(p for stack in order.values() for p in stack),CTX/'overlays/mathlib/fix']:expect(p)
    expect(SOURCE_PANEL,exact=True,overlay=True)
    for src,dst in project_binds().items():
        expect(src);expect(dst,rw,True)
        a=src.stat();b=dst.stat();require((a.st_dev,a.st_ino)==(b.st_dev,b.st_ino),('bind source mismatch',src,dst))
    for k in order:
        expect(buildpoint(k),rw,True,True)
        for p in (TCTX/'overlays'/k/'upper',TCTX/'overlays'/k/'work'):expect(p,rw,rw)
    for p in (A,I):expect(p,rw,rw)
    expect(run/'worker',True,True);return out

def exact_add_tree():
    expected={Path(row[0])/row[3]:row[5] for row in rows682 if row[4]=='SUPPLY'}
    require(len(expected)==294,'incomplete or duplicated ADD manifest')
    directories={parent for rel in expected for parent in rel.parents}
    found_dirs=set();found_files=set()
    def fail(err):raise err
    for name,children,files in os.walk(ADD,topdown=True,onerror=fail,followlinks=False):
        root=Path(name);rel_root=root.relative_to(ADD)
        st=root.lstat()
        require(rel_root in directories and stat.S_ISDIR(st.st_mode) and root.resolve(strict=True)==root
                and stat.S_IMODE(st.st_mode)==0o700 and st.st_uid==os.geteuid(),root)
        found_dirs.add(rel_root)
        for child in children:
            p=root/child
            require(p.relative_to(ADD) in directories and stat.S_ISDIR(p.lstat().st_mode),p)
        for child in files:
            p=root/child;rel=p.relative_to(ADD);st=p.lstat()
            require(rel in expected and stat.S_ISREG(st.st_mode) and st.st_uid==os.geteuid() and st.st_nlink==1
                    and oct(stat.S_IMODE(st.st_mode))==expected[rel],p)
            found_files.add(rel)
    require(found_dirs==directories and found_files==set(expected),'unexpected or missing physical ADD path')
    return dict(files=len(found_files),directories=len(found_dirs))

def extra_physical():
    # Check the entire highest-priority lower, then verify all selected content in the same observation.
    tree=exact_add_tree()
    agg=hashlib.sha256(); n=0;bytesum=0;sup=0
    for pkg,m,e,rel,action,mode,donor_mode,size,g,h,src,old in rows682:
        p=Path(src);data,_,st=C.read(p)
        require(git_id(data)==dict(bytes=int(size),git_sha=g,sha256=h) and oct(stat.S_IMODE(st[5]))==donor_mode,p)
        if action=='SUPPLY':
            fp=ADD/pkg/rel;b,_,t=C.read(fp)
            require(t[6]==os.geteuid() and t[7]==1 and b==data and oct(stat.S_IMODE(t[5]))==mode,fp);sup+=1
        else:
            require(action=='EXISTING',action);op=Path(old);b,_,t=C.read(op)
            require(data==b and oct(stat.S_IMODE(t[5]))==mode,op)
        agg.update((pkg+'\t'+rel+'\t'+h+'\t'+mode+'\n').encode());n+=1;bytesum+=len(data)
    require((n,bytesum,sup)==(682,43594587,294),'physical 682/294')
    return dict(files=n,bytes=bytesum,supplied=sup,sha256=agg.hexdigest(),supply_tree=tree)
def family_trace(module,root,src,*,modern,fresh=False):
    # Hash actual file bytes with both identities: Lake's fixed hash32x2 output token and Git/SHA-256.
    stem=root/'lib/lean'/P.rel_module(module,'.olean');p=stem.with_suffix('.trace')
    tr=C.json_data(C.read(p)[0]);keys=C.trace_hashes(tr,modern);srcraw=C.read(src)[0]
    require(C.source_modern(srcraw)==modern and tr['schemaVersion']=='2025-09-10' and
            tr.get('synthetic',False) is False and tr['outputs']['m'] is modern,(module,'mode/schema'))
    source_hash=C.lake_bytes(srcraw)
    if 'inputs' in tr:
        ins=tr['inputs'];rel=P.rel_module(module)
        hits=[v for v in ins if isinstance(v,list) and len(v)==2 and isinstance(v[0],str)
              and (str(v[0])==str(rel) or str(v[0]).endswith('/'+str(rel)))]
        require(len(hits)==1 and hits[0][1]==source_hash and any(isinstance(v,list) and len(v)==2
                and v[0]==f'Lean 4.35.0, commit {B.LEAN_REV}' for v in ins),(module,'source or toolchain binding'))
        if fresh:
            require((REPO/Path(hits[0][0])).resolve(strict=True)==src,(module,'foreign project source'))
    elif fresh:raise ValueError('Fresh project family lacks a detailed trace/source row: '+module)
    values={}
    for e,token in keys.items():
        q=root/'ir'/P.rel_module(module,'.c') if e=='c' else stem.with_suffix('.'+e)
        b=C.read(q)[0];hp=Path(str(q)+'.hash');hashbytes=C.read(hp)[0]
        require(len(b)>0 and C.lake_bytes(b)==token and hashbytes==token.encode(),(module,e,'Lake content/trace'))
        values[e]=git_id(b);values[e+'.hash']=git_id(hashbytes)
    values['trace']=git_id(C.read(p)[0]);require(len(values)==(15 if modern else 7),module)
    if not modern:
        for e in ('.olean.server','.olean.private','.ir','.ir.sig'):
            require(all(not os.path.lexists(str(stem.with_suffix(e))+end) for end in ('','.hash')),(module,'legacy companion',e))
    return dict(source=git_id(srcraw),trace=values['trace'],depHash=tr['depHash'],files=values)
def extra_merged(allow_changes):
    agg=hashlib.sha256();changes=[];nums=collections.Counter()
    for pkg,m,e,rel,action,mode,donor_mode,size,g,h,src,old in rows682:
        p=buildpoint(pkg)/rel;data,_,st=C.read(p);ident=git_id(data);mo=oct(stat.S_IMODE(st[5]))
        if ident!=dict(bytes=int(size),git_sha=g,sha256=h) or mo!=mode:
            up=TCTX/'overlays'/pkg/'upper'/rel
            require(allow_changes and up.resolve(strict=True)==up and up.is_file(),('unexplained copy-up',p))
            raw,_,us=C.read(up);require(raw==data and us[6]==os.geteuid() and
                        oct(stat.S_IMODE(us[5]))==mo,('upper/merged',p))
            changes.append([pkg,rel,h,ident,mode,mo])
        nums[action]+=1
        agg.update(f'{pkg}\t{rel}\t{ident["bytes"]}\t{ident["git_sha"]}\t{ident["sha256"]}\t{mo}\n'.encode())
    require(nums=={'SUPPLY':294,'EXISTING':388},'merged 682')
    traces={}
    for mod,rec in sorted(inventory46.items()):
        pkg=rec['package'];src=LAKE/'packages'/pkg/('src/Foundations' if pkg=='globalEmbedding' else '')/P.rel_module(mod)
        require(git_id(C.read(src)[0])['git_sha']==rec['fixed_source']['git_sha'],src)
        traces[mod]=family_trace(mod,buildpoint(pkg),src,modern=(pkg=='mathlib'))['trace']
    return dict(files=682,scope=dict(nums),ordered_sha256=agg.hexdigest(),changes=changes,
                trace_set_identity=git_id(json.dumps(traces,sort_keys=True,separators=(',',':')).encode()))
def products(direct=False,role=None):
    if direct:
        result={};root=role
        for mod in PFILES:
            q=root/NB/(mod+'.olean');raw,_,st=C.read(q)
            require(len(raw)>0 and st[7]==1 and st[6]==os.geteuid(),q);result[mod]=git_id(raw)
        expected={(NB/(mod+'.olean')).as_posix() for mod in PFILES}
        require({p.relative_to(root).as_posix() for p in root.rglob('*') if not p.is_dir()}==expected,root)
        return result
    result={}
    for mod in PFILES:
        full='CriticalEmbedding.NewBatch10.'+mod
        result[full]=family_trace(full,LAKE/'build',REPO/NB/(mod+'.lean'),modern=False,fresh=True)
        for ext in C.all_exts(False):
            rel=C.artifact_rel(full,ext);logical=LAKE/'build'/rel;owned=TCTX/'project/build'/rel
            require(owned.resolve(strict=True)==owned and os.path.samefile(owned,logical),('formal family origin',owned))
            data,_,st=C.read(owned)
            require(st[6]==os.geteuid() and git_id(data)==result[full]['files'][ext],('formal facet differs',owned))
    return result
def assumptions(mode):
    if mode=='freeze':return None
    f=evidence(spec['freeze']); ip=evidence(spec['independent_pre'])
    req_values(f,dict(state='VERIFIED_T29_PREBUILD_VIEW',mode='freeze',bindings=binding(),exit_code=0,native_started=False))
    require(not f['locks'] and not f['commands'] and f['records']['source']['effective_project']['count']==1504
            and f['records']['before_artifacts']['changes']==[] and f['records']['extra']['changes']==[],'stale pre')
    req_values(ip,dict(decision='PASS_ACTUAL_T29_INDEPENDENT_PRE',freeze_sha256=spec['freeze']['sha256'],
                      effective_manifest_sha256=EFFECTIVE_SHA,existing_files=46642,extra_files=682,
                      source_mappings=93,source_trees=11,heads=10,project_files=1504,snapshot_files=6,
                      retained_mode_exceptions=28,expected_directories_empty=True))
    if mode in ('post','diagnose'):
        nr=evidence(spec['native_receipt'])
        require(nr['bindings']==binding() and nr['freeze']==spec['freeze'] and nr['independent_pre']==spec['independent_pre'],'different round')
        if mode=='post':
            require(nr['state']=='T29_TWELVE_EXIT_ZERO_AWAIT_RO_POST' and nr['exit_code']==0 and nr['native_started'] is True
                    and nr['namespace_quiescent'] and [c['step']for c in nr['commands']]==STEPS
                    and all(c['exit_code']==0 and c['started']for c in nr['commands'])
                    and len(nr['locks'])==2 and all(l['acquired'] and 'closed_utc'in l for l in nr['locks']),'actual twelve gates required')
        else:require(nr['state']=='STOPPED' and nr['exit_code'] and nr.get('namespace_quiescent') is True,'quiescent failed round only')
    return f
def snapshot_audit():
    checked=S.validate_sources(include_outputs=True);raw=S.contents()
    suffix=P.MIRROR_TAILS['T29'].encode();proof=raw['K']
    require(proof.endswith(suffix),'private query commands changed')
    proof=proof[:-len(suffix)]
    for n in P.PRIVATE_NAMES['T29']:
        old=b'\nprivate theorem '+n.encode()+b' ';require(proof.count(old)==1,n);proof=proof.replace(old,b'\nexample ',1)
    require(proof==raw['Q'],'private bodies mismatch')
    return checked
def read_contract():
    result=read_sources();result['six_sources']=snapshot_audit()
    result['canonical_views']={}
    for mod,key in zip(PFILES,['P','Q']):
        path=REPO/NB/(mod+'.lean');raw=C.read(path)[0]
        require(raw==C.read(TCTX/'panel'/(mod+'.lean'))[0]==C.read(H/NB/(mod+'.lean'))[0],path)
        result['canonical_views'][mod]=git_id(raw)
    return result
def fresh_start():
    for p in [*project_binds(),*[TCTX/'overlays'/k/'upper' for k in order]]:
        require(p.is_dir() and not any(p.iterdir()),f'pre-existing write output: {p}')
    for role in [A,I]:
        require(all(p.is_dir() and not p.is_symlink() for p in role.rglob('*')),role)
    for n in PFILES:
        for e in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean','.trace']:
            require(not os.path.lexists(LAKE/'build/lib/lean'/NB/(n+e)),n+e)
def command_spec(idx,paths):
    step=STEPS[idx];lean=B.BIN/'lean';lake=B.BIN/'lake'
    cwd=H;env=native_env();u=list(P.STRICT)
    if idx<2:return ([lean if idx==0 else lake,'--version'],cwd,env,(),None)
    if idx in (8,9):
        return ([lake,'--no-cache','build']+(['CriticalEmbedding.NewBatch10.FlatJetImageChecks'] if idx==8 else []),
                REPO,env,(),None)
    role=A if idx in (2,3) else I
    official=idx in (10,11)
    if official:
        args=[lake,'env','lean',*u,'--root='+str(H)];cwd=REPO
    else:
        args=[lean,*u,'--root='+str(H)];env['LEAN_PATH']=os.pathsep.join(map(str,[role,*paths]))
    if idx in (2,3,4,5):
        n=PFILES[(idx-2)%2];outfile=role/NB/(n+'.olean');src=H/NB/(n+'.lean')
        require(not os.path.lexists(outfile),outfile)
        subjects=(NAME,) if n==PFILES[0] else ()
        return (args+['-o',outfile,src],cwd,env,subjects,outfile)
    public=idx in (6,10);name='T29PublicAudit.lean' if public else 'T29PrivateAudit.lean'
    return (args+[H/name],cwd,env,(NAME,) if public else tuple(PRIV),None)
def object_ref(path):
    data,_,st=C.read(path)
    require(data and stat.S_ISREG(st[5]),path)
    return dict(path=str(path),device=st[0],inode=st[1],mode=oct(stat.S_IMODE(st[5])),**git_id(data))

def direct_lineage(commands,idx,resolved):
    prior=2 if idx==3 else 4
    require(idx in (3,5,6,7),'not an import of the fresh direct P')
    output=commands[prior]['direct_artifact']
    actual=resolved['CriticalEmbedding.NewBatch10.FlatJetImage']['object']
    wanted=(A if idx==3 else I)/NB/'FlatJetImage.olean'
    require(output==actual and actual['path']==str(wanted),('direct P producer/consumer',STEPS[idx],actual,output))
    return dict(producer_gate=prior+1,consumer_gate=idx+1,object=actual)

def formal_resolution(*,built):
    # The workspace puts package library/bin dirs before the inherited toolchain search.
    # Excluding a competing root is independent of the internal order of the ten dependencies.
    mod='CriticalEmbedding.NewBatch10.FlatJetImage'
    def absent(path):
        require(path.parent.resolve(strict=False)==path.parent and not os.path.lexists(path),('formal shadow or alias',path))
        return str(path)
    configs={};lib_exclusions={};bin_exclusions={}
    for package,src,build in [('project',REPO,LAKE/'build')]+[(k,LAKE/'packages'/k,buildpoint(k)) for k in sorted(pins)]:
        options=[src/n for n in ('lakefile.lean','lakefile.toml') if (src/n).is_file()]
        require(len(options)==1,(package,'unique registered config'))
        path=options[0];data=C.read(path)[0];configs[package]=dict(path=str(path),**git_id(data))
        # The complete frozen configurations use Lake's default package folders.
        require(not re.search(rb'\b(?:buildDir|leanLibDir|binDir)\b',data),(package,'configured search folders need a new review'))
        if package!='project':
            lib=build/'lib/lean'
            lib_exclusions[package]=[absent(lib/'CriticalEmbedding'),absent(lib/'CriticalEmbedding.olean')]
        bin_exclusions[package]=absent(build/'bin/lean')
    require(len(lib_exclusions)==10 and len(bin_exclusions)==11 and
            'LEAN_PATH' not in native_env() and native_env()['PATH'].split(os.pathsep)[0]==str(B.BIN),'effective search context')
    compiler=object_ref(B.BIN/'lean')
    require(compiler['sha256']=='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
            and os.access(B.BIN/'lean',os.X_OK),'pinned lake env executable')
    rel=C.artifact_rel(mod,'olean');logical=LAKE/'build'/rel;physical=TCTX/'project/build'/rel
    if built:
        actual=object_ref(logical);owned=object_ref(physical)
        require(os.path.samefile(logical,physical) and
                {k:v for k,v in actual.items() if k!='path'}=={k:v for k,v in owned.items() if k!='path'},
                ('formal P does not resolve to this generation',actual,owned))
    else:
        absent(logical);absent(physical);actual=owned=None
    return dict(configs=configs,excluded_module_roots=lib_exclusions,excluded_executables=bin_exclusions,
                compiler=compiler,project_library=str(LAKE/'build/lib/lean'),formal_P=actual,owned_P=owned)


def direct_resolve(idx,paths):
    role=A if idx in (2,3) else I
    mods=(['GlobalEmbedding.Offline.TaylorAlongLine','Mathlib.Topology.MetricSpace.HausdorffDimension']
          if idx in (2,4) else ['CriticalEmbedding.NewBatch10.FlatJetImage'])
    paths=[role,*paths];ans={}
    for m in mods:
        top=m.split('.')[0]
        root=next((p for p in paths if (p/top).is_dir() or (p/(top+'.olean')).exists()),None)
        want=role if top=='CriticalEmbedding' else buildpoint('globalEmbedding' if top=='GlobalEmbedding' else 'mathlib')/'lib/lean'
        require(root==want,('wrong top-level resolution',m,root,want));path=root/P.rel_module(m,'.olean')
        ans[m]=dict(root=str(root),object=object_ref(path))
    return ans
def record_command(worker,state,idx,paths):
    step=STEPS[idx];argv,cwd,env,subj,outfile=command_spec(idx,paths);argv=list(map(str,argv))
    item=dict(step=step,argv=argv,cwd=str(cwd),env=env,started=False,exit_code=None,capacity=capacity())
    if idx in range(2,8):item['direct_resolution']=direct_resolve(idx,paths)
    if idx in (3,5,6,7):item['direct_lineage']=direct_lineage(state['commands'],idx,item['direct_resolution'])
    if idx>=8:
        item['formal_resolution']=formal_resolution(built=idx>8)
        expected=state['records']['resolved_after_G9' if idx>8 else 'pre_formal_search']
        require(item['formal_resolution']==expected,('changed formal origin',step))
    state['commands'].append(item);write_json(worker/'state.json',state,True)
    require(item['capacity']['admissible'],'resource gate');so=worker/(step+'.stdout');se=worker/(step+'.stderr')
    try:
        with so.open('xb') as fout,se.open('xb') as ferr:
            item['spawn_intent_utc']=now();write_json(worker/'state.json',state,True)
            child=subprocess.Popen(argv,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=fout,stderr=ferr,start_new_session=False,close_fds=True)
            item.update(started=True,pid=child.pid,pgid=os.getpgid(child.pid),started_utc=now())
            write_json(worker/'state.json',state,True)
            item['exit_code']=child.wait(timeout=spec['timeout_seconds'] if idx>=8 else spec['strict_timeout_seconds'])
            require(item['exit_code']==0,f'{step} failed: {item["exit_code"]}')
            os.fsync(fout.fileno());os.fsync(ferr.fileno())
        data=so.read_bytes();err=se.read_bytes();text=data.decode('utf-8')
        item.update(stdout=dict(path=str(so),**git_id(data)),stderr=dict(path=str(se),**git_id(err)),finished_utc=now())
        if idx==0:require('version 4.35.0,'in text and B.LEAN_REV in text,'Lean revision')
        elif idx==1:require('5.0.0-src+eb6cafb'in text and 'Lean version 4.35.0'in text,'Lake version')
        elif idx not in (8,9):
            require(not err.strip(),'strict stderr');item['axioms']=P.parse_reports(text,list(subj))
            if idx in (6,7,10,11):
                item['full_types']=P.type_blocks(text,[NAME,NAME] if idx in (6,10) else PRIV)
            else:require(not P.RECORD.sub('',text).strip(),f'unexpected strict output {step}')
            if outfile:
                raw,_,st=C.read(outfile);require(raw and st[7]==1 and st[6]==os.geteuid(),outfile)
                item['direct_artifact']=object_ref(outfile)
                require(C.digest_fields(item['direct_artifact'])==git_id(raw) and
                        (item['direct_artifact']['device'],item['direct_artifact']['inode'])==st[:2],('direct output changed',outfile))
        write_json(worker/'state.json',state,True)
        return item
    except BaseException as exc:abort_worker(worker,state,exc)
def observable(cmd):
    # Comparison preserves display sequence and each named axiom set independently.
    return [cmd['full_types'],[[k,sorted(v)] for k,v in cmd['axioms'].items()]]

def wait_for_host(run,out):
    write_json(out/'pid-ready.json',dict(worker_pid=os.getpid(),namespace=os.readlink('/proc/self/ns/pid')),True)
    deadline=time.monotonic()+min(120,spec['wrapper_timeout_seconds'])
    while not (run/'pid-authority.json').is_file():
        require(time.monotonic()<deadline,'No private PID authority');time.sleep(0.1)
    a=C.json_data((run/'pid-authority.json').read_bytes())
    require(a['namespace']==os.readlink('/proc/self/ns/pid') and a['worker_pid']==os.getpid(),'wrong PID authority')
def guarded_results(native,run,records):
    # Re-read direct diagnostics and query output against the immutable native receipt during POST.
    nrpath=Path(spec['native_receipt']['path']);parent=nrpath.parent/'worker'
    require(nrpath.parent.parent==HERE and nrpath.name=='receipt.json' and parent.resolve(strict=True)==parent,'bad native log root')
    actual={}
    for idx,c in enumerate(native['commands']):
        require(c['step']==STEPS[idx] and c['started'] is True and c['exit_code']==0,'gate count/exit')
        logs={}
        for stream in ('stdout','stderr'):
            p=parent/(c['step']+'.'+stream)
            require(p==Path(c[stream]['path']),'unbound native log')
            raw=read_fixed(p,c[stream]['sha256']);require(git_id(raw)==C.digest_fields(c[stream]),p)
            logs[stream]=raw
        if idx in (0,1,8,9):continue
        public=idx in (2,4,6,10)
        subj=[NAME] if public else (PRIV if idx in (7,11) else [])
        text=logs['stdout'].decode('utf8')
        require(not logs['stderr'].strip() and P.parse_reports(text,subj)==c['axioms'],'axiom recheck')
        if idx in (6,7,10,11):
            require(P.type_blocks(text,[NAME,NAME] if public else PRIV)==c['full_types'],'actual full type recheck')
            actual[idx]=observable(c)
        else:require(not P.RECORD.sub('',text).strip(),'strict extra output')
    cmds=native['commands'];paths=[Path(p) for p in records['source']['actual_direct_roots']]
    for i in (3,5,6,7):
        resolved=direct_resolve(i,paths)
        require(resolved==cmds[i]['direct_resolution'] and
                direct_lineage(cmds,i,resolved)==cmds[i]['direct_lineage'],('POST direct P chain',i+1))
    current=records['resolved_after_G9']
    require(current==cmds[9]['formal_resolution']==cmds[10]['formal_resolution']==cmds[11]['formal_resolution'],
            'G9 product must supply G10 default and both official queries')
    require(cmds[8]['formal_resolution']==records['pre_formal_search']==dict(current,formal_P=None,owned_P=None) and
            C.digest_fields(current['formal_P'])==records['official_after_explicit']['CriticalEmbedding.NewBatch10.FlatJetImage']['files']['olean'],
            'POST disagrees with empty G9 entry, configurations, compiler, or current official P')
    require(actual[6]==actual[10] and actual[7]==actual[11],'direct and official query full types or axiom sets differ')
    require(records['query_pairs']==dict(public=actual[6],private=actual[7]),'query evidence changed')
def worker(req):
    mode=req['mode'];run=Path(req['round']);out=run/'worker'
    require(Path.cwd()==REPO and os.readlink('/proc/self/ns/mnt')!=req['host_mount_ns']
            and os.readlink('/proc/self/ns/pid')!=req['host_pid_ns'] and os.readlink('/proc/self/ns/net')==req['host_net_ns']
            and seccomp_count()==(req['host_seccomp_filters']+1,0),'unexpected namespace or seccomp')
    for fd in os.listdir('/proc/self/fd'):
        if int(fd)<=2:continue
        try:os.fstat(int(fd))
        except OSError:continue
        raise ValueError(f'inherited unexpected fd {fd}')
    state=dict(mode=mode,state='CHECKING',bindings=binding(),started_utc=now(),records={},commands=[],
               accepted_new_names=0,native_started=False)
    write_json(out/'state.json',state,True);rec=state['records']
    try:
        approved=assumptions(mode);rec['mount_evidence']=mount_checks(mode,run)
        rec['source']=read_contract();rec['donors_before']=underlying_inputs();rec['extra_donors']=extra_physical()
        paths=[Path(x)for x in rec['source']['actual_direct_roots']]
        require(len(paths)==9 and len(set(paths))==9,'nine direct roots')
        if mode in ('native','freeze'):
            fresh_start()
            rec['pre_formal_search']=formal_resolution(built=False)
            rec['before_artifacts']=relevant_files(out,'before');rec['extra']=extra_merged(False)
            if mode=='freeze':state['state']='VERIFIED_T29_PREBUILD_VIEW'
            else:
                for key in ('source','donors_before','extra_donors','pre_formal_search','before_artifacts','extra'):
                    require(rec[key]==approved['records'][key],('freeze drift',key))
                wait_for_host(run,out)
                for idx in range(12):
                    check_anchor()
                    c=record_command(out,state,idx,paths)
                    if idx==8:
                        rec['official_after_explicit']=products();rec['resolved_after_G9']=formal_resolution(built=True)
                        dig=rec['official_after_explicit']['CriticalEmbedding.NewBatch10.FlatJetImage']['files']['olean']
                        require(C.digest_fields(rec['resolved_after_G9']['formal_P'])==dig,'G9 source and family disagree')
                    if idx in (3,5):rec['direct_'+('A' if idx==3 else 'I')]=products(True,A if idx==3 else I)
                    if idx in (10,11):
                        earlier=state['commands'][idx-4]
                        require(observable(c)==observable(earlier),'full type or individual axiom set differs: '+c['step'])
                    check_anchor()
                rec['query_pairs']={'public':observable(state['commands'][6]),'private':observable(state['commands'][7])}
                require(products()==rec['official_after_explicit'],'official families changed between explicit and fresh')
                state['state']='T29_TWELVE_GATES_EXIT_ZERO'
        elif mode=='post':
            auth=evidence(spec['native_receipt']);before=approved['records'];executed=auth['records']
            for key in ('source','donors_before','extra_donors'):
                require(rec[key]==before[key]==executed[key],key)
            rec['official_after_explicit']=products();rec['direct_A']=products(True,A);rec['direct_I']=products(True,I)
            for key in ('official_after_explicit','direct_A','direct_I'):
                require(rec[key]==executed[key],key)
            rec['pre_formal_search']=before['pre_formal_search'];rec['resolved_after_G9']=formal_resolution(built=True)
            require(rec['pre_formal_search']==executed['pre_formal_search'] and
                    rec['resolved_after_G9']==executed['resolved_after_G9'],'formal PRE/G9/POST source mismatch')
            rec['query_pairs']=executed['query_pairs'];guarded_results(auth,run,rec)
            state['state']='VERIFIED_T29_READONLY_OUTPUTS_AWAIT_CONTENT_REVIEW'
        else:
            rec['prior_failed_receipt']=spec['native_receipt']
            state['state']='DIAGNOSTIC_READONLY_PARTIAL_OUTPUTS'
        if mode in ('native','post','diagnose'):
            rec['output_tree']=enumerate_outputs(out)
            if mode!='diagnose':
                rec['after_artifacts']=relevant_files(out,'after',allow_changes=True);rec['after_extra']=extra_merged(True)
                if mode=='post':
                    require(rec['output_tree']['canonical_sha256']==executed['output_tree']['canonical_sha256']
                            and rec['after_artifacts']==executed['after_artifacts'] and rec['after_extra']==executed['after_extra'],
                            'actual post view differs')
        require(read_contract()==rec['source'] and underlying_inputs()==rec['donors_before'] and
                extra_physical()==rec['extra_donors'],'source or donor drift')
        check_anchor()
        state.update(native_started=any(c['started']for c in state['commands']),finished_utc=now())
        write_json(out/'state.json',state,True);return 0
    except BaseException as exc:
        if mode=='native':abort_worker(out,state,exc)
        state.update(state='STOPPED',error=repr(exc),error_trace=traceback.format_exc(),finished_utc=now())
        write_json(out/'state.json',state,True);return 1



def host():
    mode=args.mode
    require(mode in ('freeze','native','post','diagnose') and re.fullmatch('t29-01b-'+mode+r'-[0-9]{2,}',args.round),
            'Fresh mode-qualified evidence directory required')
    out=HERE/args.round
    out.mkdir(mode=0o700,exist_ok=False);(out/'worker').mkdir(mode=0o700)
    fsync_dir(out);fsync_dir(HERE)
    state=dict(schema='B10.T29.independent.validation.v1',state='PREPARING',mode=mode,input_spec=dict(path=str(args.spec),sha256=args.spec_sha256),
               created_utc=now(),locks=[],commands=[],native_started=False,accepted_new_names=0,
               historical_names=107,S1='UNACCEPTED',T29='UNACCEPTED',Theorem1='OPEN')
    def save():write_json(out/'receipt.json',state,True)
    fds=[];proc=None;filter_fd=None;supervised={};code=1
    save()
    try:
        read_inputs();state['bindings']=binding();save()
        assumptions(mode)
        if mode!='freeze':state.update(freeze=spec['freeze'],independent_pre=spec['independent_pre'])
        if mode in ('post','diagnose'):state['native_receipt']=spec['native_receipt']
        req=dict(schema='B10.T29.independent.inner.v1',mode=mode,round=str(out),spec=str(args.spec),spec_sha256=args.spec_sha256,
                 host_mount_ns=os.readlink('/proc/self/ns/mnt'),host_pid_ns=os.readlink('/proc/self/ns/pid'),
                 host_net_ns=os.readlink('/proc/self/ns/net'),host_seccomp_filters=seccomp_count()[0],bindings=binding())
        if mode=='native':
            require(all(type(spec['budgets'].get(k)) is int and spec['budgets'][k]>0 for k in
                        ('runtime_ram_floor_bytes','runtime_tmp_floor_bytes')),'Runtime emergency floors required')
            hold_original_locks(fds,state,save);check_fds(fds)
            req['lock_evidence']=[dict(r) for _,r in fds]
            observed=capacity();state['prelaunch_capacity']=observed;save()
            require(observed['admissible'],'Native resource gate')
        request=out/'request.json'
        args.request_sha=write_json(request,req)['sha256']
        filter_fd=os.open(FILTER_PATH,os.O_RDONLY|os.O_NOFOLLOW)
        require(git_id(os.read(filter_fd,97))['sha256']==FILTER_SHA,'Opened wrong seccomp filter')
        os.lseek(filter_fd,0,os.SEEK_SET)
        cmd=mount_argv(mode,out,request,filter_fd)
        state.update(state='STARTING_SANDBOX',wrapper_argv=cmd,request_sha256=args.request_sha)
        save()
        flags=(signal.SIGINT,signal.SIGTERM,signal.SIGHUP)
        for sig in flags:signal.signal(sig,lambda signum,frame:stop_signals.append(signum))
        so=out/'wrapper.stdout';se=out/'wrapper.stderr'
        t0=time.monotonic();sampled=0
        with so.open('xb') as sout,se.open('xb')as serr:
            try:
                require(not stop_signals,'Interrupted before launch')
                proc=subprocess.Popen(cmd,env=native_env(),cwd=REPO,stdin=subprocess.DEVNULL,stdout=sout,stderr=serr,
                                      start_new_session=True,close_fds=True,pass_fds=(filter_fd,))
                state.update(state='OBSERVING_SANDBOX',wrapper_pid=proc.pid,wrapper_start=now());save()
                while proc.poll() is None:
                    require(not stop_signals,f'Interrupted: {stop_signals}')
                    require(time.monotonic()-t0<=spec['wrapper_timeout_seconds'],'Wrapper deadline')
                    if mode=='native':
                        check_fds(fds)
                        ready=out/'worker/pid-ready.json'
                        if not supervised and ready.is_file():
                            handshake=C.json_data(ready.read_bytes())
                            supervised=pidfd_for_children(proc.pid,handshake)
                            state['supervised_namespace']=dict(namespace=handshake['namespace'],
                                namespace_init_host_pid=supervised[1][0],worker_host_pid=supervised[handshake['worker_pid']][0])
                            save()
                            write_json(out/'pid-authority.json',handshake,True)
                        if supervised:
                            require(not(out/'worker/abort').exists(),'Private worker requested immediate abort')
                            if any(exited(fd) for inner,(p,fd) in supervised.items() if inner!=1):
                                terminal=C.json_data((out/'worker/state.json').read_bytes())
                                require(terminal.get('state')=='T29_TWELVE_GATES_EXIT_ZERO' and 'finished_utc' in terminal,
                                        'Worker exited before recording terminal success')
                        if time.monotonic()-sampled>=4:
                            sampled=time.monotonic();obs=capacity();size=soft_output_size();b=spec['budgets']
                            scratch=kernel_work_observations(details=False)
                            visible_allocated=size['allocated_bytes']+scratch['visible_allocated_bytes']
                            sample=dict(utc=now(),effective_ram=obs['effective'],tmp_free=obs['tmp']['available'],
                                        tmp_free_inodes=obs['tmp']['inodes'],cow_and_project=size,
                                        kernel_work=scratch,combined_visible_allocated_bytes=visible_allocated)
                            with (out/'memory-samples.jsonl').open('a',encoding='utf8') as stream:
                                stream.write(json.dumps(sample)+'\n');stream.flush();os.fsync(stream.fileno())
                            require(obs['effective']>=b['runtime_ram_floor_bytes'] and obs['tmp']['available']>=b['runtime_tmp_floor_bytes']
                                    and visible_allocated<=b['cow_bytes'],'Runtime sampled resource threshold exceeded')
                    check_anchor()
                    q=os.statvfs(HERE);require(q.f_bavail*q.f_frsize>=spec['budgets']['log_bytes'] and
                                              q.f_favail>=spec['budgets']['log_inodes'],'Evidence reserve exhausted')
                    try:proc.wait(timeout=1)
                    except subprocess.TimeoutExpired:pass
            finally:
                if proc is not None:
                    quiesce(supervised,proc)
                    state['wrapper_exit']=proc.returncode;state['wrapper_finish']=now()
                    state['namespace_quiescent']=bool(supervised and exited(supervised[1][1]))
                    if mode=='native' and state['namespace_quiescent']:
                        state['host_kernel_work_after_namespace_exit']=dict(
                            utc=now(),**kernel_work_observations(details=True))
                os.fsync(sout.fileno());os.fsync(serr.fileno())
        require(proc is not None and proc.returncode==0,'Sandbox or worker failed')
        body=C.json_data((out/'worker/state.json').read_bytes())
        require(body['bindings']==binding() and body['state']=={'freeze':'VERIFIED_T29_PREBUILD_VIEW','native':
             'T29_TWELVE_GATES_EXIT_ZERO','post':'VERIFIED_T29_READONLY_OUTPUTS_AWAIT_CONTENT_REVIEW','diagnose':'DIAGNOSTIC_READONLY_PARTIAL_OUTPUTS'}[mode],
             'Worker did not complete')
        check_anchor()
        if mode=='native':check_fds(fds)
        state.update(state={'freeze':'VERIFIED_T29_PREBUILD_VIEW','native':'T29_TWELVE_EXIT_ZERO_AWAIT_RO_POST',
                    'post':'VERIFIED_T29_READONLY_OUTPUTS_AWAIT_CONTENT_REVIEW','diagnose':'DIAGNOSTIC_READONLY_PARTIAL_OUTPUTS'}[mode],records=body['records'],
                    commands=body['commands'],native_started=body['native_started'])
        code=0
    except BaseException as e:
        code=72 if isinstance(e,V.Busy) else 1
        state.update(state='BUSY_NO_PAYLOAD' if code==72 else 'STOPPED',error=repr(e),error_trace=traceback.format_exc())
    finally:
        try:
            for name in ('wrapper.stdout','wrapper.stderr','memory-samples.jsonl','worker/state.json'):
                p=out/name
                if p.is_file():
                    state[name]=dict(path=str(p),**git_id(p.read_bytes()))
            p=out/'worker/state.json'
            if p.is_file():
                observed=C.json_data(p.read_bytes())
                state['commands']=observed['commands']
                state['native_started']=any(c['started']for c in observed['commands'])
                if not state['native_started'] and code and any('spawn_intent_utc'in c for c in observed['commands']):
                    state['native_started']=None
                    state['native_observation']='Payload launch intent recorded; child-start result missing.'
                for step in observed['commands']:
                    for key in ('stdout','stderr'):
                        log=out/'worker'/(step['step']+'.'+key)
                        if log.is_file():
                            data=log.read_bytes()
                            with log.open('rb') as stream:os.fsync(stream.fileno())
                            if key in step:require(git_id(data)==C.digest_fields(step[key]),'Raw log changed')
                            step[key]=dict(path=str(log),**git_id(data))
        except BaseException as e:
            code=code or 1;state['post_error']=repr(e);state['state']='STOPPED'
        finally:
            for p,fd in supervised.values():os.close(fd)
            if filter_fd is not None:os.close(filter_fd)
            while fds:
                fd,r=fds.pop()
                try:os.close(fd);r['closed_utc']=now()
                except BaseException as e:code=code or 1;state['release_error']=repr(e);state['state']='STOPPED'
        state.update(exit_code=code,finished_utc=now());save()
    return code


def main():
    global args
    os.umask(0o077)
    if len(sys.argv)==4 and sys.argv[1]=='inner':
        request=Path(sys.argv[2]);load_reviewed();req=C.json_data(read_fixed(request,sys.argv[3]))
        run=Path(req['round']);require(request==run/'request.json' and run.parent==HERE,'Invalid worker authority')
        args=argparse.Namespace(spec=Path(req['spec']),spec_sha256=req['spec_sha256'])
        read_inputs()
        require(req['bindings']==binding(),'Changed outer authority')
        hoststate=C.json_data((run/'receipt.json').read_bytes())
        require(hoststate['request_sha256']==sys.argv[3] and hoststate['state'] in ('STARTING_SANDBOX','OBSERVING_SANDBOX'),
                'Outer controller is not active')
        if req['mode']=='native':
            require(len(req['lock_evidence'])==2 and all(r['acquired'] for r in req['lock_evidence']) and
                    tuple((r['path'],r['device'],r['inode'])for r in req['lock_evidence'])==
                    tuple((str(k),*v)for k,v in B.LOCKS.items()),'Missing two real outer observations')
        return worker(req)
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=['freeze','native','post','diagnose']);cli.add_argument('round')
    cli.add_argument('--spec',type=Path,required=True);cli.add_argument('--spec-sha256',required=True)
    args=cli.parse_args();load_reviewed();return host()



if __name__=='__main__':
    sys.exit(main())
