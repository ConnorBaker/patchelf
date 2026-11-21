"""Compare existing-text requests and an absent-path control with the actual standalone stored path operation."""
from pathlib import Path
import argparse, json, re, subprocess as sp, sys, tempfile
sys.dont_write_bytecode=True
from observe import digest, inspect

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('sdk',type=Path)
args=parser.parse_args()
here=Path(__file__).resolve().parent
manifest=json.loads((here/'manifest.json').read_bytes())
out=[]
with tempfile.TemporaryDirectory() as tmp:
    for system,name in [('nix','nix'),('conda','openssl'),('nix','libc.so.6')]:
        f,=[r for r in manifest['files'] if r['system']==system and Path(r['path']).name==name]
        src=Path(f['path']);before=src.read_bytes()
        assert digest(before)==f['sha256']
        paths=re.findall(rb'\((RPATH|RUNPATH)\).*?\[(.*?)\]',sp.check_output(['readelf','-Wd',src]))
        wanted=paths[0][1] if paths else b''
        assert len(paths)==(0 if name=='libc.so.6' else 1)
        dest=Path(tmp)/'output';sentinel=b'unpublished';dest.write_bytes(sentinel)
        p=sp.run([sys.executable,here.parent.parent/'replay.py',args.sdk.resolve(),'--apply',
                  src,wanted.decode('utf-8'),dest],capture_output=True)
        after=dest.read_bytes()
        record=dict(path=str(src),source_sha256=digest(before),request=wanted.decode(),
                    status=p.returncode,stderr=p.stderr.decode().strip(),output_sha256=digest(after))
        if p.returncode==0:
            d=inspect(after)
            assert d['path_tags']==[[15]]*3
            assert d['active_digest']==[digest(wanted)]*3
            assert len(before)==len(after)
            record['changed_positions']=[i for i in range(len(before)) if before[i]!=after[i]]
        else:
            assert p.returncode==1 and after==sentinel and 'Traceback' not in record['stderr']
        if not paths:assert p.returncode==1
        assert digest(src.read_bytes())==f['sha256']
        out.append(record)
print(json.dumps(out,indent=2))
