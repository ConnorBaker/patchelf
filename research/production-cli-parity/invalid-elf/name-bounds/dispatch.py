"""Check that name admission precedes observations, explicit writes and legacy commands."""
from pathlib import Path
import argparse,hashlib,json,subprocess,tempfile
p=argparse.ArgumentParser()
for key in ('fixtures','candidate','previous','out'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();results={}
def sha(b):return hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
 d=Path(tmp);output=d/'out'
 for file in ('invalid-shrstrtab-zero','invalid-shdr-name'):
  source=a.fixtures/file;before=source.read_bytes()
  for label,cmd in [('debug',['--add-debug-tag']),('print',['--print-os-abi']),('query-before-mutation',['--print-os-abi','--add-debug-tag']),('path',['--set-rpath','/x']),('needed',['--replace-needed','libc.so.6','libx.so']),('set-abi',['--set-os-abi','Linux']),('legacy-print',['print-os-abi']),('legacy-parse',['parse']),('legacy-validate',['validate'])]:
   row={'source':sha(before)}
   for k in ('candidate','previous'):
    output.write_bytes(b'sentinel')
    r=subprocess.run([getattr(a,k),*cmd,*(['--output',str(output)] if not label.startswith('legacy-') else []),source],capture_output=True,timeout=15)
    row[k]={'exit':r.returncode,'stdout':r.stdout.decode().strip(),'stderr':r.stderr.decode().strip(),'sentinel':output.read_bytes()==b'sentinel'}
    assert source.read_bytes()==before
    if k=='candidate':assert r.returncode>0 and not r.stdout and row[k]['sentinel'],(label,row)
   results[file+'/'+label]=row
a.out.write_text(json.dumps(results,indent=2)+'\n')
