import os, stat, json, hashlib, urllib.request, urllib.parse, datetime, sys
parent='/workspace/scratch/b4ae3891f810/recovery-20261207-04'
target_dir=parent+'/official-assets-01'
url='https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst'
expected_size=594481375
expected_sha='7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d'
def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def emit(v):
    print(json.dumps(v,sort_keys=True),flush=True)
s=os.lstat(parent)
assert stat.S_ISDIR(s.st_mode) and not stat.S_ISLNK(s.st_mode) and s.st_dev==65040 and s.st_ino==656942 and s.st_uid==os.getuid()
v=os.statvfs(parent)
assert v.f_bavail*v.f_frsize>expected_size+67108864, 'Insufficient free bytes'
assert not os.path.lexists(target_dir), 'New data directory must not exist'
os.mkdir(target_dir,0o700)
d=os.lstat(target_dir)
path=target_dir+'/lean-4.35.0-linux.tar.zst'
fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
h=hashlib.sha256(); total=0; next_progress=67108864; began=utc()
try:
    with urllib.request.urlopen(url,timeout=30) as response:
        final=urllib.parse.urlsplit(response.url)
        assert response.status==200 and final.scheme=='https' and final.hostname=='release-assets.githubusercontent.com'
        assert int(response.headers['Content-Length'])==expected_size
        emit({'phase':'response','utc':utc(),'status':response.status,'final_host':final.hostname,'expected_bytes':expected_size,'directory_dev':d.st_dev,'directory_ino':d.st_ino})
        while True:
            block=response.read(1048576)
            if not block:
                break
            total+=len(block)
            assert total<=expected_size
            h.update(block)
            view=memoryview(block)
            while view:
                n=os.write(fd,view)
                assert n>0
                view=view[n:]
            if total>=next_progress:
                emit({'phase':'transfer','bytes':total})
                next_progress+=67108864
    assert total==expected_size and h.hexdigest()==expected_sha, 'Archive identity mismatch'
    os.fsync(fd)
    os.fchmod(fd,0o444)
    f=os.fstat(fd)
    assert stat.S_ISREG(f.st_mode) and f.st_nlink==1 and f.st_size==expected_size
finally:
    os.close(fd)
read_fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
try:
    before=os.fstat(read_fd); rh=hashlib.sha256(); reread=0
    while True:
        block=os.read(read_fd,1048576)
        if not block:
            break
        rh.update(block); reread+=len(block)
    after=os.fstat(read_fd)
finally:
    os.close(read_fd)
assert (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
assert reread==expected_size and rh.hexdigest()==expected_sha
receipt={'decision':'PASS_ACTUAL_OFFICIAL_ARCHIVE_DOWNLOAD_AND_FULL_READBACK','utc':[began,utc()],'url':url,'path':path,'bytes':total,'sha256':h.hexdigest(),'readback_sha256':rh.hexdigest(),'physical':{'dev':after.st_dev,'inode':after.st_ino,'uid':after.st_uid,'mode':oct(stat.S_IMODE(after.st_mode)),'nlink':after.st_nlink},'directory':{'dev':d.st_dev,'inode':d.st_ino,'mode':oct(stat.S_IMODE(d.st_mode))},'archive_extracted':False,'programs_executed_from_archive':0,'Lean_or_Lake_commands':0,'shared_locks_created_or_acquired':0}
emit(receipt)
receipt_path=target_dir+'/download-readback.json'
rfd=os.open(receipt_path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
try:
    payload=(json.dumps(receipt,sort_keys=True,indent=2)+'\n').encode()
    view=memoryview(payload)
    while view:
        n=os.write(rfd,view); assert n>0; view=view[n:]
    os.fsync(rfd); os.fchmod(rfd,0o444)
finally:
    os.close(rfd)
