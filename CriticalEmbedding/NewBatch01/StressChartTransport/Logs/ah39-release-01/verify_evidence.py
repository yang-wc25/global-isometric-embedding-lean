from pathlib import Path
import argparse,base64,gzip,hashlib,json,sys
def ident(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
parser=argparse.ArgumentParser(description='Verify AH39 raw evidence bytes; never executes stored scripts.')
parser.add_argument('--show',help='Print the exact UTF-8 text of one indexed raw member.')
args=parser.parse_args()
root=Path(__file__).resolve().parent
index=json.loads((root/'EVIDENCE_INDEX.json').read_bytes())
found=False;count=0;total=0
for record in index['packs']:
    packed=(root/record['file']).read_bytes()
    assert ident(packed)=={k:record[k] for k in ('bytes','sha256','git_blob')}
    envelope=json.loads(packed)
    compressed=base64.b64decode(''.join(envelope['payload_base64_chunks']),validate=True)
    assert ident(compressed)==envelope['gzip']
    payload=gzip.decompress(compressed)
    assert ident(payload)==envelope['payload']
    pack=json.loads(payload)
    assert len(pack['files'])==envelope['member_count']==len(record['members'])
    for item,expected in zip(pack['files'],record['members'],strict=True):
        raw=''.join(pack['lines'][i] for i in item['line_indices']).encode('utf8')
        expected_id={k:item[k] for k in ('bytes','sha256','git_blob')}
        assert ident(raw)==expected_id
        assert {k:v for k,v in item.items() if k!='line_indices'}==expected
        count+=1;total+=len(raw)
        if args.show==item['path']:
            assert not found
            sys.stdout.buffer.write(raw);found=True
if args.show:
    if not found:parser.error('member not found')
else:
    print(json.dumps({'verified_raw_members':count,'verified_raw_bytes':total,'stored_scripts_executed':0}))
