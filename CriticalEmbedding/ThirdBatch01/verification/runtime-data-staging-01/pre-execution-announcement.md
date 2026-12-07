【第三批 #1/10｜原共享协调者：唯一官方工具链数据展开已完成双静审，登记一次执行】

续原7460550479/7460678379与7472663450。复用NB10已取回官方Lean4.35.0归档及TB07的现成数据展开程序，不重复下载。当前仅登记根协调者即将进行的一次**数据展开**；不创建新共享锁，不执行包中程序，不激活Lean/Lake，也不把原A1两项UNKNOWN及未观测释锁改成已结束。

唯一目标是 /workspace/shared/critical-lean-staging-20261207-1adacf27 ，归档内容置其下 lean-4.35.0-linux。新目标以mkdir排他创建，若已存在即失败保留，不清理覆盖。实际容量门将在已打开的父目录上重新核3333685248B和18576可用inode；此预算只覆盖工具链。全18571成员与固定索引逐项比较，其中17925普通文件全部再次完整读回，13内部相对链接最后建立并核终点。归档同FD前后整SHA，脚本由冻结host启动器同FD读入并按固定SHA验证后才执行其内存原字。成功必须同时有真实exit0、同inode双完成票、零FAILED、全成员清单及原独审独立复读；单个marker不算完成。

已实际只读校验TB07缓存ZIP461329077B：root工具fa8aac exit0，Git00f7746e3621ab725efffbc1259d22e0a0fcd35a，SHA7e0f71b0148c08419eece17c487a112a5dc844a6f36be8013487d2。9171个扁平ltar仅核中央目录，本次未重算成员CRC或加载缓存。当前实际脚本/计划全文root工具592970 exit0；原脚本/计划全文及缓存读取为fa8aac exit0。源脚本和计划均0444，TB07原件不动。NB10九包源码恢复认领保持不变，其他窗无需再展开一份工具链。

下面持久保留本次两份冻结原字和双方原静审票。目标内容展开后仍是data-only；旧执行域接管与原生验收另需原合同的实际证据。数学工作同时按SR1.D原头继续。Theorem1 OPEN。

### 适配脚本

15662B; Git `80fa4ec4ad293ab4fc0fda729e6f37b289316c34`; SHA256 `6eb483fa43e16629855722e585457ca30251743bd83117c778d7ff72f3ee87d0`.

```python
#!/usr/bin/env python3
"""Materialize the fixed official Lean release as data. Do not run any bundled program."""
import collections
import datetime
import hashlib
import json
import os
import resource
import stat
import sys
import tarfile
import zstandard
from pathlib import Path

BASE = Path("/workspace/shared")
SOURCE_PATH = Path("/workspace/scratch/tb01-recovery-data-20261207-plan/materialize-official-toolchain-data-tb01.py")
SUPPLIER = Path("/workspace/scratch/b4ae3891f810/recovery-20261207-04/official-assets-01")
TAR = SUPPLIER / "lean-4.35.0-linux.tar.zst"
INDEX = SUPPLIER / "member-index.json"
TARGET = "critical-lean-staging-20261207-1adacf27"
TOP = "lean-4.35.0-linux"
ARC_SHA = "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d"
IDX_SHA = "cf857b188b262fae3a946b994e74e3f4957f449674c186893f1cbb7360104f8a"
NOFOLLOW = os.O_NOFOLLOW | os.O_CLOEXEC
DIR = os.O_RDONLY | os.O_DIRECTORY | NOFOLLOW
NEW = os.O_WRONLY | os.O_CREAT | os.O_EXCL | NOFOLLOW
BLOCK = 1024 * 1024

def check(condition, reason):
    if not condition:
        raise ValueError(reason)

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def stamp(s):
    return (s.st_dev, s.st_ino, s.st_mode, s.st_uid, s.st_nlink,
            s.st_size, s.st_mtime_ns, s.st_ctime_ns)

def jsondata(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n").encode()

def triple(data):
    header = b"blob " + str(len(data)).encode() + b"\0"
    return {"bytes":len(data), "git":hashlib.sha1(header + data).hexdigest(),
            "sha256":hashlib.sha256(data).hexdigest()}

def digest_stream(source, length, sink=None):
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(length).encode() + b"\0")
    count = 0
    while block := source.read(BLOCK):
        count += len(block)
        check(count <= length, "excess file data")
        sha.update(block)
        git.update(block)
        if sink is not None:
            sink.write(block)
    check(count == length, "short file data")
    return {"bytes":count, "git":git.hexdigest(), "sha256":sha.hexdigest()}

def source_fingerprint(fp, path, inode, size):
    s = os.fstat(fp.fileno())
    check(stamp(s) == stamp(path.lstat()), f"input identity: {path}")
    check((s.st_dev, s.st_ino, s.st_uid, s.st_nlink, s.st_mode, s.st_size) ==
          (65040, inode, 1000, 1, stat.S_IFREG | 0o444, size), f"input stat: {path}")
    return stamp(s)

def verified_source_identity():
    """Bind the exact frozen bytes executed by the approved launcher to its open file."""
    binding = globals().get("_tb01_source_binding")
    check(isinstance(binding, tuple) and len(binding) == 4, "use the frozen host launcher")
    fd, source_bytes, baseline, expected_sha256 = binding
    observed = os.fstat(fd)
    check(stamp(observed) == baseline == stamp(SOURCE_PATH.lstat()), "script identity drift")
    check(stat.S_ISREG(observed.st_mode) and stat.S_IMODE(observed.st_mode) == 0o444
          and observed.st_uid == 1000 and observed.st_nlink == 1, "script file attributes")
    check(os.pread(fd, len(source_bytes) + 1, 0) == source_bytes, "script descriptor bytes")
    check(stamp(os.fstat(fd)) == baseline == stamp(SOURCE_PATH.lstat()), "script changed during check")
    identity = triple(source_bytes)
    check(identity["sha256"] == expected_sha256, "approved script digest")
    return identity

def validate_index(rows):
    expected_modes = {("0",0o644):17908, ("0",0o755):17, ("5",0o755):633, ("2",0o777):13}
    check(len(rows) == 18571, "index length")
    kinds = collections.Counter()
    table = {}
    for n,t,size,mode,link in rows:
        parts = n.split("/")
        check(n.isascii() and parts[0] == TOP and not any(p in ("",".","..") for p in parts)
              and "\\" not in n and "\0" not in n and n not in table, f"unsafe path: {n}")
        check((t,mode) in expected_modes and isinstance(size,int) and size >= 0, f"type or mode: {n}")
        check(t == "0" or size == 0, f"non-file data: {n}")
        check((t == "2") == bool(link), f"link encoding: {n}")
        kinds[t,mode] += 1
        table[n] = (t,size,mode,link)
    check(kinds == expected_modes, "type counts")
    check(sum(row[1] for row in table.values()) == 3137937793, "logical size")
    for n in table:
        parent = n.rpartition("/")[0]
        check(n == TOP or table[parent][0] == "5", f"non-directory ancestor: {n}")
    # All thirteen fixed links are same-directory basename targets. Resolve complete chains.
    targets = {}
    for n,(t,_,_,_) in table.items():
        if t != "2":
            continue
        cur = n
        seen = set()
        while table[cur][0] == "2":
            leaf = table[cur][3]
            check(cur not in seen and leaf.isascii() and leaf not in ("",".","..")
                  and not any(c in leaf for c in "/\\\0"), f"unsafe or cyclic link: {n}")
            seen.add(cur)
            cur = cur.rsplit("/",1)[0] + "/" + leaf
            check(cur in table, f"missing link target: {n}")
        check(table[cur][0] == "0", f"non-regular link target: {n}")
        targets[n] = cur
    return table,targets

def write_exclusive(dirfd, name, data):
    with os.fdopen(os.open(name, NEW, 0o600, dir_fd=dirfd), "wb") as fp:
        fp.write(data)
        fp.flush()
        os.fchmod(fp.fileno(),0o444)
        os.fsync(fp.fileno())
    with os.fdopen(os.open(name,os.O_RDONLY|NOFOLLOW,dir_fd=dirfd),"rb") as fp:
        check(fp.read() == data, f"evidence readback: {name}")

def main():
    check(len(sys.argv) == 1 and os.getuid() == 1000 and sys.flags.isolated and sys.dont_write_bytecode,
          "fixed parent-approved host launcher with isolated Python and no bytecode")
    script_identity = verified_source_identity()
    check(BASE.resolve(strict=True) == BASE and SUPPLIER.resolve(strict=True) == SUPPLIER, "provider path")
    stamps = {}
    for p,ino,mode in [(BASE,655361,0o755),(SUPPLIER,657968,0o700)]:
        s = p.lstat()
        check((s.st_dev,s.st_ino,s.st_uid,s.st_mode) == (65040,ino,1000,stat.S_IFDIR|mode), str(p))
        stamps[p] = (s.st_dev,s.st_ino)
    with os.fdopen(os.open(INDEX,os.O_RDONLY|NOFOLLOW),"rb") as idx:
        idx_pre = source_fingerprint(idx,INDEX,658056,1524978)
        raw = idx.read()
        check(hashlib.sha256(raw).hexdigest() == IDX_SHA, "fixed index SHA")
        check(idx_pre == source_fingerprint(idx,INDEX,658056,1524978), "index drift")
    rows=json.loads(raw)
    table,targets=validate_index(rows)
    base_fd = os.open(BASE,DIR)
    out_fd = None
    dirs = {}
    started = utc()
    def check_destination_binding():
        actual_base = os.fstat(base_fd)
        for s in (actual_base, BASE.lstat()):
            check((s.st_dev,s.st_ino,s.st_uid,s.st_mode) ==
                  (65040,655361,1000,stat.S_IFDIR|0o755), "frozen destination parent")
        if out_fd is not None:
            a = os.fstat(out_fd)
            for s in (os.stat(TARGET,dir_fd=base_fd,follow_symlinks=False),(BASE/TARGET).lstat()):
                check((s.st_dev,s.st_ino,s.st_uid,s.st_mode) ==
                      (a.st_dev,a.st_ino,1000,stat.S_IFDIR|0o700), "public destination identity")
    try:
        check_destination_binding()
        with os.fdopen(os.open(TAR,os.O_RDONLY|NOFOLLOW),"rb") as archive:
            arc_pre = source_fingerprint(archive,TAR,657969,594481375)
            check(hashlib.file_digest(archive,"sha256").hexdigest() == ARC_SHA,"archive SHA before")
            archive.seek(0)
            fs = os.fstatvfs(base_fd)
            block = fs.f_frsize
            payload = sum(((size+block-1)//block)*block for t,size,_,_ in table.values() if t=="0")
            # Allow two filesystem blocks per entry for metadata, directory and evidence storage.
            required = payload + 2*block*len(rows)
            available = fs.f_bavail*block
            check(available >= required and fs.f_favail >= len(rows)+5, "free space or inodes")
            soft,_ = resource.getrlimit(resource.RLIMIT_NOFILE)
            held = len(os.listdir("/proc/self/fd"))
            check(soft == resource.RLIM_INFINITY or soft >= held+633+8,"open-file limit")
            check_destination_binding()
            os.mkdir(TARGET,0o700,dir_fd=base_fd)
            out_fd = os.open(TARGET,DIR,dir_fd=base_fd)
            check(os.fstat(out_fd).st_dev == 65040, "unexpected destination filesystem")
            check_destination_binding()
            dirs[""] = out_fd
            values = {}
            for name,(t,size,mode,link) in sorted(table.items(),key=lambda item:item[0].count("/")):
                if t == "5":
                    par,_,leaf=name.rpartition("/")
                    os.mkdir(leaf,0o700,dir_fd=dirs[par])
                    dirs[name]=os.open(leaf,DIR,dir_fd=dirs[par])
            count = 0
            with zstandard.ZstdDecompressor().stream_reader(archive,read_across_frames=True,closefd=False) as stream:
                with tarfile.open(fileobj=stream,mode="r|") as tar:
                    for m in tar:
                        check(count < len(rows), "extra archive member")
                        check([m.name,m.type.decode("ascii"),m.size,m.mode,m.linkname] == rows[count],
                              f"archive differs from fixed index at {count}")
                        count += 1
                        if m.type != b"0":
                            continue
                        par,_,leaf=m.name.rpartition("/")
                        fd=os.open(leaf,NEW,0o600,dir_fd=dirs[par])
                        with os.fdopen(fd,"wb") as dest, tar.extractfile(m) as source:
                            d=digest_stream(source,m.size,dest)
                            dest.flush()
                            os.fchmod(fd,m.mode & 0o555)
                            os.fsync(fd)
                            values[m.name]=(d,os.fstat(fd).st_ino)
                # Drain the frame so the host decoder checks its final state and checksum.
                while stream.read(BLOCK):
                    pass
            check(count == len(rows) and archive.tell()==594481375, "incomplete archive traversal")
            for name in targets:
                par,_,leaf=name.rpartition("/")
                os.symlink(table[name][3],leaf,dir_fd=dirs[par])
            for name,fd in sorted(dirs.items(),key=lambda item:-item[0].count("/")):
                if name:
                    os.fchmod(fd,0o555)
                    os.fsync(fd)
            # Reopen and hash every regular file. Verify every final path, link chain and directory set.
            kids=collections.defaultdict(set)
            for n in table:
                par,_,leaf=n.rpartition("/")
                kids[par].add(leaf)
            for n,fd in dirs.items():
                check(set(os.listdir(fd)) == kids[n], f"unexpected directory contents: {n}")
            manifest = bytearray()
            for name,t,size,mode,link in rows:
                par,_,leaf=name.rpartition("/")
                parent=dirs[par]
                st=os.stat(leaf,dir_fd=parent,follow_symlinks=False)
                row={"archive_path":name,"type":t,"source_mode":mode,"bytes":size,
                     "destination_dev":st.st_dev,"destination_inode":st.st_ino,
                     "destination_mode":stat.S_IMODE(st.st_mode)}
                check(st.st_dev==65040 and st.st_uid==1000, name)
                if t=="0":
                    d,ino=values[name]
                    check(stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_size==size
                          and st.st_ino==ino and row["destination_mode"]==(mode&0o555),name)
                    with os.fdopen(os.open(leaf,os.O_RDONLY|NOFOLLOW,dir_fd=parent),"rb") as copied:
                        check(stamp(os.fstat(copied.fileno()))==stamp(st),name)
                        check(digest_stream(copied,size)==d,name)
                        check(stamp(os.fstat(copied.fileno()))==stamp(st),name)
                    row.update(d)
                elif t=="5":
                    check(stat.S_ISDIR(st.st_mode) and st.st_ino==os.fstat(dirs[name]).st_ino
                          and row["destination_mode"]==0o555,name)
                else:
                    check(stat.S_ISLNK(st.st_mode) and st.st_nlink==1 and row["destination_mode"]==0o777
                          and os.readlink(leaf,dir_fd=parent)==link,name)
                    end=os.stat(leaf,dir_fd=parent,follow_symlinks=True)
                    check(stat.S_ISREG(end.st_mode) and end.st_dev==65040 and end.st_ino==values[targets[name]][1],name)
                    row.update(link_text=link,link_text_identity=triple(link.encode()),
                               resolved_member=targets[name],resolved_inode=end.st_ino)
                manifest.extend(jsondata(row))
            archive.seek(0)
            check(hashlib.file_digest(archive,"sha256").hexdigest()==ARC_SHA,"archive SHA after")
            check(arc_pre==source_fingerprint(archive,TAR,657969,594481375),"archive identity changed")
            check(stamp(INDEX.lstat())==idx_pre,"index identity changed")
            for p,(dev,ino) in stamps.items():
                check((p.lstat().st_dev,p.lstat().st_ino)==(dev,ino),f"base path changed: {p}")
            check_destination_binding()
            check(verified_source_identity() == script_identity, "script drift before evidence publication")
            write_exclusive(out_fd,"MEMBERS.jsonl",manifest)
            receipt={"status":"PASS_COMPLETE_READONLY_DATA_VIEW","started":started,"finished":utc(),
                     "source_archive":str(TAR),"source_sha256":ARC_SHA,"source_before_after":arc_pre,
                     "source_index_sha256":IDX_SHA,"output_tree":str(BASE/TARGET/TOP),
                     "source_entries":len(rows),"regular":17925,"directories":633,"symlinks":13,
                     "logical_regular_bytes":3137937793,"member_manifest":triple(manifest),
                     "free_bytes_before":available,"required_free_bytes":required,
                     "free_bytes_after":os.fstatvfs(base_fd).f_bavail*block,
                     "python":sys.version,"zstandard":zstandard.__version__,
                     "script":script_identity, "script_source":str(SOURCE_PATH),
                     "script_binding":"verified bytes executed from one retained read-only source descriptor",
                     "archive_programs_executed":0,"lean_lake_commands":0,"shared_locks":0}
            write_exclusive(out_fd,"COMPLETE.prepared.json",jsondata(receipt))
            os.fsync(out_fd)
            # linkat is atomic and refuses an existing completion marker. Retain the prepared bytes.
            os.link("COMPLETE.prepared.json","COMPLETE.json",src_dir_fd=out_fd,dst_dir_fd=out_fd,
                    follow_symlinks=False)
            os.fsync(out_fd)
            os.fsync(base_fd)
            check_destination_binding()
            check(verified_source_identity() == script_identity, "script drift at completion")
            print(json.dumps(receipt,sort_keys=True),flush=True)
    except BaseException as exc:
        if out_fd is not None:
            try:
                write_exclusive(out_fd,"FAILED.json",jsondata({"status":"FAILED_OR_INCOMPLETE",
                                "utc":utc(),"error":repr(exc),"archive_programs_executed":0}))
            except OSError:
                pass
        raise
    finally:
        for n,fd in dirs.items():
            if n:
                os.close(fd)
        if out_fd is not None:
            os.close(out_fd)
        os.close(base_fd)

if __name__=="__main__":
    main()
```

### 冻结计划（含唯一原字argv）

10209B; Git `c880d1dfbf220705f838ecd90b2b998dc8ac394e`; SHA256 `d0eb0b1951cb3c818b4b65d218fa13abada7e619da26b6e3b5a7cc65039d47d3`.

```json
{
  "schema": "TB01.official-toolchain-data-staging.review.v1",
  "state": "FROZEN_FOR_STATIC_REVIEW_ONLY",
  "purpose": "Place one byte-verified copy of the pinned official toolchain archive contents in the registered TB01 data staging directory. A completed data tree is distinct from an active runtime.",
  "owner": "ThirdBatch01 coordinates the shared data staging path under Issue 1 comment 7472663450.",
  "authority": "This file records a proposed operation. Only the TB01 root may later authorize the single data run after root and original independent review. This review performs no materialization.",
  "source_provenance": {
    "provider": "ThirdBatch07",
    "reference_issue_comment": 7472862916,
    "original_script": {
      "path": "/workspace/scratch/c07-recovery-20261207/toolchain-data-plan-01/materialize-toolchain-data-v2.py",
      "bytes": 14183,
      "git": "4e8d257e26fda659420804bfbd0abfb9196bf374",
      "sha256": "4c43c1f27aea068fd9b027d7b1c51d8ec86729104ce6602008f610f9044e2338"
    },
    "original_frozen_plan": {
      "path": "/workspace/scratch/c07-recovery-20261207/toolchain-data-plan-01/FROZEN-INPUTS-AND-PLAN-v2.json",
      "bytes": 4803,
      "git": "71f2634b1348c620736eb926965b40abf7a2d099",
      "sha256": "502e628bfcf9845411ed5496d095ef6e1e195bd507f5cd50326730b8b9b79f65"
    },
    "original_independent_review_manifest": {
      "path": "/workspace/scratch/c07-recovery-20261207/independent-toolchain-data-plan-review-01/manifest.json",
      "bytes": 1430,
      "git": "9ed8a514a98bd69c262a18be19aadd21c0b30ce2",
      "sha256": "28054fd85aea7c126789c8e960df5955680ed62f5da7148e292c3c7366b438d4"
    },
    "original_review_scope": "The original v2 vote covers source and data layout for its original private target. The TB01 path and source-launch changes require a fresh review."
  },
  "script": {
    "path": "/workspace/scratch/tb01-recovery-data-20261207-plan/materialize-official-toolchain-data-tb01.py",
    "source_mode": "0444",
    "bytes": 15662,
    "git": "80fa4ec4ad293ab4fc0fda729e6f37b289316c34",
    "sha256": "6eb483fa43e16629855722e585457ca30251743bd83117c778d7ff72f3ee87d0"
  },
  "future_argv": [
    "/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3",
    "-I",
    "-B",
    "-c",
    "import hashlib\nimport os\nimport stat\nimport sys\n\npath, expected_sha256, expected_size_text = sys.argv[1:]\nexpected_size = int(expected_size_text)\ndef stamp(st):\n    return (st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_nlink, st.st_size,\n            st.st_mtime_ns, st.st_ctime_ns)\n\nif not (sys.flags.isolated and sys.dont_write_bytecode and os.getuid() == 1000):\n    raise RuntimeError(\"unexpected host Python flags or user\")\nif os.path.realpath(path) != path:\n    raise RuntimeError(\"unexpected script path resolution\")\nfd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC | os.O_NONBLOCK)\nwith os.fdopen(fd, \"rb\") as source:\n    st = os.fstat(fd)\n    baseline = stamp(st)\n    if (not stat.S_ISREG(st.st_mode) or stat.S_IMODE(st.st_mode) != 0o444\n            or st.st_uid != 1000 or st.st_nlink != 1 or st.st_size != expected_size\n            or baseline != stamp(os.lstat(path))):\n        raise RuntimeError(\"unexpected source identity\")\n    raw = source.read(expected_size + 1)\n    if (len(raw) != expected_size or hashlib.sha256(raw).hexdigest() != expected_sha256\n            or baseline != stamp(os.fstat(fd)) or baseline != stamp(os.lstat(path))):\n        raise RuntimeError(\"frozen source mismatch\")\n    sys.argv = [path]\n    namespace = {\"__name__\": \"__main__\", \"__file__\": path,\n                 \"_tb01_source_binding\": (fd, raw, baseline, expected_sha256)}\n    exec(compile(raw, path, \"exec\", dont_inherit=True), namespace)\n",
    "/workspace/scratch/tb01-recovery-data-20261207-plan/materialize-official-toolchain-data-tb01.py",
    "6eb483fa43e16629855722e585457ca30251743bd83117c778d7ff72f3ee87d0",
    "15662"
  ],
  "host_launcher_identity": {
    "bytes": 1450,
    "git": "e3a7369f9ee5558f10ad8706947170fefdd4169e",
    "sha256": "8f3d305aea4e42975815e3f6ebe10774720f2e716d11f8daced2e9f95ba983fa",
    "encoding": "UTF-8; terminal LF included; the exact -c argument is future_argv[4]."
  },
  "source_descriptor_binding": [
    "The host launcher opens one read-only O_NOFOLLOW source descriptor, checks its uid, mode, link count, size, public path and stable stat, and hashes its bytes against the separately reviewed frozen identity before compiling anything.",
    "The exact immutable bytes that passed this check are passed to Python compile and exec. The descriptor remains open throughout the proposed run. The materializer verifies those bytes by pread on the same descriptor, compares public-path and descriptor stat, records their identity before creating outputs and before publishing evidence, and checks again after the final parent fsync.",
    "Use the literal, independently reviewed argument array. Starting the script directly omits its source binding and will fail before any staging write."
  ],
  "inputs": {
    "archive": "/workspace/scratch/b4ae3891f810/recovery-20261207-04/official-assets-01/lean-4.35.0-linux.tar.zst",
    "bytes": 594481375,
    "sha256": "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
    "dev": 65040,
    "inode": 657969,
    "mode": "0444",
    "nlink": 1,
    "header_index": "/workspace/scratch/b4ae3891f810/recovery-20261207-04/official-assets-01/member-index.json",
    "index_sha256": "cf857b188b262fae3a946b994e74e3f4957f449674c186893f1cbb7360104f8a",
    "member_index_bytes": 1524978,
    "member_index_inode": 658056
  },
  "destination": {
    "parent": "/workspace/shared",
    "parent_expected": {
      "device": 65040,
      "inode": 655361,
      "uid": 1000,
      "mode": "0755",
      "kind": "directory"
    },
    "supplier_directory_expected": {
      "device": 65040,
      "inode": 657968,
      "uid": 1000,
      "mode": "0700",
      "kind": "directory"
    },
    "exclusive_new_root": "/workspace/shared/critical-lean-staging-20261207-1adacf27",
    "exclusive_new_root_mode": "0700",
    "archive_top": "lean-4.35.0-linux",
    "toolchain_data_tree": "/workspace/shared/critical-lean-staging-20261207-1adacf27/lean-4.35.0-linux",
    "top_level_evidence": [
      "MEMBERS.jsonl",
      "COMPLETE.prepared.json",
      "COMPLETE.json"
    ],
    "failure_evidence": "FAILED.json when writable",
    "parent_or_input_modes_changed": false
  },
  "expected_counts": {
    "total": 18571,
    "regular": 17925,
    "directories": 633,
    "relative_internal_symlinks": 13,
    "exec_regular": 17,
    "other_regular": 17908,
    "logical_regular_bytes": 3137937793
  },
  "space": {
    "observed_at_utc": "2026-12-07T05:44:03.828278+00:00",
    "observation_chunk": "5d544f",
    "filesystem_block": 4096,
    "logical_regular_bytes": 3137937793,
    "regular_files_rounded_bytes": 3181551616,
    "metadata_allowance_bytes": 152133632,
    "required_with_metadata": 3333685248,
    "required_free_inodes": 18576,
    "observed_available_bytes": 15447683072,
    "observed_available_inodes": 1263591,
    "observed_open_file_soft_limit": 16384,
    "required_open_files": "current open FD count plus 633 directory FDs and 8 additional FDs",
    "unreserved_estimated_remaining_bytes": 12113997824,
    "scope": "Values are observations, not reserved space. Repeat fstatvfs and the file descriptor limit check on the opened parent immediately before the exclusive mkdir. This budget is for the toolchain only."
  },
  "prechecks": [
    "Only same prevalidated input paths and fixed directory identities. Open original archive using O_NOFOLLOW; use same descriptor for pre/post whole-file SHA and decompression.",
    "Complete fixed member-index prevalidation. Every member unique, every parent a real directory; all 13 same-directory symlink chains terminate at a stored regular file.",
    "Exclusive new root, directory descriptors for all archive directories, O_EXCL/O_NOFOLLOW for regular files. Set 0444 or 0555 from original exec bits, preserve symlink texts.",
    "Read through the entire decompressed stream with the host Python zstandard library. Verify every actual tar header against ordered index. No subprocess, bundled code, shared config or lock.",
    "The opened parent descriptor, its public pathname, and subsequently the new target descriptor and its full public path are bound to matching device, inode, uid, directory type and mode before writing, before publication and after evidence fsync."
  ],
  "completion_predicate": [
    "Script process actually exits 0. Require COMPLETE.json and COMPLETE.prepared.json same inode with identical full JSON, no FAILED.json and expected fixed source/complete data-only status.",
    "Check the MEMBERS.jsonl bytes/Git/SHA named by the receipt. 18571 records bind every regular source and destination by SHA256, Git, byte count and mode/inode, every directory by mode/inode, every link by actual text and final verified regular target.",
    "Treat an interrupted or failed staging directory as incomplete. Keep it intact; never retry against the consumed name or infer completion from existing files.",
    "No archive uid/gid, mtime, or write bits are restored; those are outside the content/layout contract. Treat runtime, loader binding, cache and proof validations as subsequent work."
  ],
  "completion_scope": "Treat PASS_COMPLETE_READONLY_DATA_VIEW as verification of this official archive content/layout only. Require actual exit 0, both hardlinked completion markers, no FAILED.json, and independent full destination/member recheck against the reviewed inputs and this script. Do not add files from other packages during this pass.",
  "handoff": {
    "installed_binaries_executed": 0,
    "lean_lake_commands": 0,
    "locks_acquired": 0,
    "created_staging_at_plan_time": false,
    "data_result_at_plan_time": null,
    "source_review_not_yet_signed_by_root_or_independent": true,
    "legacy_A1_dependency_exit": null,
    "legacy_A1_controller_exit": null,
    "legacy_A1_lock_release_unobserved": true,
    "no_runtime_or_generation_switch": true
  }
}
```

### root原静审票

1870B; Git `e215a85075f2916321c4de0eaf595bd9247dc62f`; SHA256 `e35ded780172524ebae2f06b4f8e9677b046b52aa04a6477bb22fb0f413b9dbd`.

```json
{"event":"TB01 root static review and data-only authority decision","utc":"2026-12-07 05:53:16 UTC","source":{"bytes":15662,"git_blob":"80fa4ec4ad293ab4fc0fda729e6f37b289316c34","sha256":"6eb483fa43e16629855722e585457ca30251743bd83117c778d7ff72f3ee87d0"},"plan":{"bytes":10209,"git_blob":"c880d1dfbf220705f838ecd90b2b998dc8ac394e","sha256":"d0eb0b1951cb3c818b4b65d218fa13abada7e619da26b6e3b5a7cc65039d47d3"},"launcher":{"bytes":1450,"git_blob":"e3a7369f9ee5558f10ad8706947170fefdd4169e","sha256":"8f3d305aea4e42975815e3f6ebe10774720f2e716d11f8daced2e9f95ba983fa"},"actual_source_read":{"chunk":"592970","exit_code":0,"bytes":[15662,10209],"full_prior_source":{"chunk":"fa8aac","bytes":[14183,4803],"exit_code":0},"method":"Read exact new bytes; reviewed full original source and complete minimal diff, all target/source binding changes and literal launcher."},"source_authority":"Original shared recovery coordinator in Issue7460550479/7460678379, continued7472663450; TB07 handoff7472862916. User authorized recovery work. No additional team or lock.","checks":"Fixed SHA/inode/read-only input descriptors, complete tar-index validation, exclusive destination and held directory FDs, safe deferred internal symlink chains, refreshed fstatvfs/inode/FD budgets, full regular-file reread, stable public path and retained exact script descriptor before/after writing, two hardlinked COMPLETE records plus no FAILED plus actual exit 0 and independent full reread required.","decision":"PASS for one root-launched data-only expansion at the exact registered target after this plan is durably registered. Native activation is not authorized.","operations_yet":{"staging_created":false,"script_executed":false,"archive_programs_executed":0,"Lean_Lake":0,"locks":0},"A1":"Old dependency/controller exits UNKNOWN; release unobserved; no generation migration.","Theorem1":"OPEN"}
```

### 独立原静审票

2252B; Git `42f04d91b294b2489b4414138dc35c978deb0af0`; SHA256 `81288c28d951f943f633587b318dec0f4dae5d949a2eeec9428fcecb5585fcf9`.

```json
{"event":"TB01 official toolchain data-only materializer independent static review","utc":"2026-12-07 05:50:55 UTC","reads":["af2a05","4fb5ab"],"source":[15662,"80fa4ec4ad293ab4fc0fda729e6f37b289316c34","6eb483fa43e16629855722e585457ca30251743bd83117c778d7ff72f3ee87d0"],"plan":[10209,"c880d1dfbf220705f838ecd90b2b998dc8ac394e","d0eb0b1951cb3c818b4b65d218fa13abada7e619da26b6e3b5a7cc65039d47d3"],"launcher":[1450,"e3a7369f9ee5558f10ad8706947170fefdd4169e","8f3d305aea4e42975815e3f6ebe10774720f2e716d11f8daced2e9f95ba983fa"],"provenance_issue":7472862916,"inspection":"Complete current source, plan, exact launcher, both ASTs. Current index wholly read/rehashed: 1524978 bytes, SHA cf857b188b262fae3a946b994e74e3f4957f449674c186893f1cbb7360104f8a. Prior actual complete 594481375-byte archive digest 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d; fresh stat only on archive.","identity":"Parent 65040/655361 uid1000 0755; supplier 65040/657968 uid1000 0700. Archive/index exact 0444, one link, inodes 657969/658056. Exclusive target absent at check. Launcher holds O_NOFOLLOW original source FD, compiles only size/digest-checked immutable bytes, materializer rechecks FD and public path before writes, before evidence and after final fsync.","verified_index":"18571 unique members; 17925 regular, 633 directories, 13 internal relative same-directory links resolving to regular files (max depth 2). Header/order compared to fixed index. Fresh computation: 3137937793 logical, 3181551616 rounded, 3333685248 required bytes and 18576 inodes; observed 15443509248 bytes and 1263430 inodes free, unreserved.","layout":"dirfd-relative exclusive files plus deferred validated links; source SHA before and after on same descriptor, every extracted regular file reopened and fully rehashed. Completion requires actual exit 0, matching hardlinked completion records, no FAILED, full member manifest and independent reread. On failure preserve consumed path; marker alone insufficient.","decision":"PASS static review for one coordinator-authorized data-only run. No staging, materializer/launcher execution, extracted program, lock, native, runtime activation or proof evidence from this review. Old A1 two exits UNKNOWN/release unobserved."}
```

