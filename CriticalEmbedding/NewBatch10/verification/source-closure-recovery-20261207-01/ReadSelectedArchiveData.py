import os,stat,subprocess,tarfile,hashlib,json,datetime,posixpath
base='/workspace/scratch/b4ae3891f810/recovery-20261207-04/official-assets-01'
archive=base+'/lean-4.35.0-linux.tar.zst'
out=base+'/selected-members-01'
prefix='lean-4.35.0-linux/'
expected={
 'bin/lean','bin/lake','include/lean/version.h','src/lean/lake/Lake/Version.lean',
 'lib/lean/Init.olean','lib/lean/Lean.olean','lib/lean/Lake.olean',
 'lib/lean/libInit_shared.so','lib/lean/libleanshared_2.so',
 'lib/lean/libleanshared_1.so','lib/lean/libleanshared.so','lib/lean/libLake_shared.so'}
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def stable(s):return(s.st_dev,s.st_ino,s.st_uid,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
def identity(b):return {'bytes':len(b),'git':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
d=os.lstat(base);assert stat.S_ISDIR(d.st_mode) and d.st_dev==65040 and d.st_ino==657968
afd=os.open(archive,os.O_RDONLY|os.O_NOFOLLOW);before=os.fstat(afd)
assert stat.S_ISREG(before.st_mode) and before.st_ino==657969 and before.st_dev==65040 and before.st_nlink==1 and before.st_size==594481375
assert not os.path.lexists(out)
os.mkdir(out,0o700)
start=utc(); rows=[]; selected=[]; seen=set(); written=set()
proc=subprocess.Popen(['/usr/bin/zstd','-dc'],stdin=afd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,close_fds=True)
try:
    with tarfile.open(fileobj=proc.stdout,mode='r|') as tf:
        for m in tf:
            name=m.name
            assert not name.startswith('/') and '..' not in name.split('/') and '\0' not in name
            assert name==prefix[:-1] or name.startswith(prefix)
            assert name not in seen;seen.add(name)
            assert m.isdir() or m.isfile() or m.issym() or m.islnk(), 'Unexpected tar type'
            rows.append([name,m.type.decode('ascii'),m.size,m.mode,m.linkname])
            rel=name[len(prefix):] if name.startswith(prefix) else ''
            if rel not in expected:
                continue
            assert m.isfile() and 0<=m.size<536870912, 'Selected member is not bounded regular data'
            src=tf.extractfile(m); assert src is not None
            flat=rel.replace('/','__'); assert flat not in written;written.add(flat)
            dest=out+'/'+flat
            fd=os.open(dest,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
            sh=hashlib.sha256(); gh=hashlib.sha1(b'blob '+str(m.size).encode()+b'\0'); n=0; head=b''
            try:
                while True:
                    block=src.read(1048576)
                    if not block:break
                    if len(head)<4096:head=(head+block)[:4096]
                    n+=len(block);assert n<=m.size;sh.update(block);gh.update(block)
                    view=memoryview(block)
                    while view:
                        z=os.write(fd,view);assert z>0;view=view[z:]
                assert n==m.size
                os.fsync(fd);os.fchmod(fd,0o444);s=os.fstat(fd)
            finally:os.close(fd);src.close()
            info={'member':name,'local_data':dest,'bytes':n,'git':gh.hexdigest(),'sha256':sh.hexdigest(),'dev':s.st_dev,'inode':s.st_ino,'mode':oct(stat.S_IMODE(s.st_mode)),'nlink':s.st_nlink}
            if rel.endswith('.olean'):
                assert head[:5]==b'olean' and head[5] in (2,3)
                info['olean_header']={'format':head[5],'flags':head[6],'version':head[7:40].rstrip(b'\0').decode(),'commit':head[40:80].rstrip(b'\0').decode(),'prefix_88_hex':head[:88].hex()}
                assert info['olean_header']['version']=='4.35.0' and info['olean_header']['commit']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
            if head[:4]==b'\x7fELF':
                result=subprocess.run(['/usr/bin/readelf','-W','-l','-d',dest],capture_output=True,timeout=15,check=False)
                assert result.returncode==0 and not result.stderr
                info['readelf_relevant']=[line.strip() for line in result.stdout.decode().splitlines() if any(x in line for x in ['Requesting program interpreter','(NEEDED)','(RPATH)','(RUNPATH)','(SONAME)'])]
                info['readelf_complete_stdout_sha256']=hashlib.sha256(result.stdout).hexdigest()
                info['ELF_class']=head[4];info['ELF_endianness']=head[5]
            if rel in ('include/lean/version.h','src/lean/lake/Lake/Version.lean'):
                assert n<=4096
                info['complete_text']=head.decode()
            if rel=='bin/lean':
                assert n==9024 and sh.hexdigest()=='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
                info['equals_original_lean_launcher']=True
            selected.append(info)
    while proc.stdout.read(1048576):pass
    stderr=proc.stderr.read()
    rc=proc.wait(timeout=30);assert rc==0 and not stderr, 'zstd did not finish cleanly'
finally:
    proc.stdout.close();proc.stderr.close()
    if proc.poll() is None:proc.terminate();proc.wait(timeout=10)
    after=os.fstat(afd);os.close(afd)
assert stable(before)==stable(after)==stable(os.lstat(archive))
missing=expected-{x['member'][len(prefix):] for x in selected}
assert not missing, 'Missing selected members '+repr(missing)
index=(json.dumps(rows,ensure_ascii=False,separators=(',',':'))+'\n').encode()
receipt={'decision':'PASS_ACTUAL_ARCHIVE_SELECTED_DATA_AND_VERSION_HEADERS','utc':[start,utc()],'archive_sha256':'7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d','archive_members':len(rows),'logical_regular_bytes':sum(x[2] for x in rows if x[1]=='0'),'member_index':identity(index),'selected':selected,'selected_count':len(selected),'selected_bytes':sum(x['bytes'] for x in selected),'original_lean_launcher_equal':True,'olean_header_checks':3,'decompressor_exit':rc,'archive_programs_executed':0,'Lean_Lake_calls':0,'shared_locks_created_or_acquired':0,'scope':'Only twelve flattened read-only data members; all other members indexed without extraction. System zstd and readelf interpreted archive/ELF data. No archive binary/library execution or import, no assembled runnable toolchain, no runtime PRE or native proof.'}
for name,data in [('member-index.json',index),('selected-data-readback.json',(json.dumps(receipt,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode())]:
    fd=os.open(base+'/'+name,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    try:
        view=memoryview(data)
        while view:
            n=os.write(fd,view);assert n>0;view=view[n:]
        os.fsync(fd);os.fchmod(fd,0o444)
    finally:os.close(fd)
print(json.dumps(receipt,ensure_ascii=False,sort_keys=True),flush=True)
