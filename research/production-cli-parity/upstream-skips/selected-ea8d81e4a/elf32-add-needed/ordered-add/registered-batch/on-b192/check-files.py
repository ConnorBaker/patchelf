"""Verify self-contained digest-addressed original and published files; optionally run the named editor."""
import argparse,gzip,hashlib,json,subprocess as sp,tarfile,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--editor',type=Path)
args=parser.parse_args();cases=json.loads(gzip.decompress((here/'commands.json.gz').read_bytes()))
def sha(b):return hashlib.sha256(b).hexdigest()
with tarfile.open(here/'files.tar.gz') as archive:
    data={f.name:archive.extractfile(f).read() for f in archive}
assert all(sha(b)==name for name,b in data.items())
declared={d['sha256'] for c in cases.values() for d in [c['original'],*c['publications'].values()]}
assert declared==set(data)
for c in cases.values():
    for d in [c['original'],*c['publications'].values()]:assert d['size']==len(data[d['sha256']])
if args.editor:
    editor=str(args.editor.resolve())
    with tempfile.TemporaryDirectory() as tmp:
        source,out=map(Path,[tmp+'/input',tmp+'/output'])
        for stem,case in cases.items():
            src=data[case['original']['sha256']];source.write_bytes(src)
            for c in case['publications'].values():
                out.write_bytes(b'sentinel');out.chmod(0o640)
                operands=sum((['--add-needed',n]for n in c['raw']),[])
                p=sp.run([editor,*operands,'--output',out,source],capture_output=True,check=True)
                assert p.stdout==p.stderr==b'' and source.read_bytes()==src and out.read_bytes()==data[c['sha256']] and out.stat().st_mode&0o777==0o640
            if stem!='duplicate':
                src=data[case['publications']['one']['sha256']];source.write_bytes(src)
                for name in ['libfoo.so','libbar.so']:
                    out.write_bytes(b'sentinel')
                    p=sp.run([editor,'--add-needed',name,'--output',out,source],capture_output=True)
                    assert p.returncode==1 and p.stdout==b'' and p.stderr==b'patchelf: insertion splits existing backing\n'
                    assert source.read_bytes()==src and out.read_bytes()==b'sentinel'
print(f"verified {len(data)} distinct original/output buffers across 25 publications")
