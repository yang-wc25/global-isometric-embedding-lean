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
