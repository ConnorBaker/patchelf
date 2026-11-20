"""Check source and pre-existing output on three separate rejected requests."""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('binary','world','out'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
errors={'section-short':'DYNAMIC section has no DT_NULL terminator','pool-linked-cut':'string table is not NUL-terminated','symbol-outside-pool':'parse failed: Patchelf.Elf.ParseError.dynsymOffsetOutOfBounds'}
sha=lambda b:hashlib.sha256(b).hexdigest()
result={}
for s,e in errors.items():
    src=a.world/('1540-output-'+s)/'source';original=src.read_bytes()
    output=a.out/s;sentinel=b'already-existing destination '+s.encode();output.write_bytes(sentinel)
    r=subprocess.run([a.binary,'--remove-rpath','--output',output,src],capture_output=True,timeout=20)
    assert r.returncode==1 and r.stderr==('patchelf: '+e+'\n').encode() and r.stdout==b'',(s,r)
    assert src.read_bytes()==original and output.read_bytes()==sentinel,s
    result[s]={'source_sha256':sha(original),'destination_before_after':sha(sentinel),'code':r.returncode,'stderr':r.stderr.decode()}
(a.out/'report.json').write_text(json.dumps(dict(binary=sha(a.binary.read_bytes()),cases=result),indent=2)+'\n')
