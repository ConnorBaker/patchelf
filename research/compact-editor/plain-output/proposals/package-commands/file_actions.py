from pathlib import Path
import json,hashlib,os,subprocess,sys
if len(sys.argv)!=6: raise SystemExit('pass upstream, selected, all-output, copy-with-printers and ADD-only executables')
from tempfile import TemporaryDirectory
work=TemporaryDirectory()
d=Path(work.name);(d/'shapes').mkdir()
subprocess.run(['sh',Path(__file__).resolve().parents[2]/'gnu-packages/fixtures.sh'],cwd=d/'shapes',check=True)
tools=map(lambda x:Path(x).resolve(),sys.argv[1:])
def run(args):return subprocess.run(args,capture_output=True,text=True,env={k:v for k,v in os.environ.items() if not k.startswith('LD_')})
tmp=d/'shapes/source';records=[]
for label,tool in zip(['upstream','selected','all_output','copy_only','flag_only'],tools):
 for shape in ('full','sectionless'):
  raw=(d/'shapes'/('app.'+shape)).read_bytes()
  for key,flags in [('plain',[]),('print-stack',['--print-execstack']),('set-stack',['--set-execstack']),('print-and-set-stack',['--print-execstack','--set-execstack']),('print-abi',['--print-os-abi']),('same-abi',['--set-os-abi','SYSV']),('new-abi',['--set-os-abi','Linux']),('new-abi-print',['--print-os-abi','--set-os-abi','Linux'])]:
   for explicit in (False,True):
    f=tmp/'input';f.write_bytes(raw);f.chmod(0o755);stamp=1000000000000000000;os.utime(f,ns=(stamp,stamp))
    out=tmp/'copy';out.write_bytes(b'sentinel');out.chmod(0o755);os.utime(out,ns=(stamp,stamp))
    dst=out if explicit else f
    ret=run([tool,*flags,*(['--output',out] if explicit else []),f])
    data=dst.read_bytes()
    if ret.returncode:
     assert data==(b'sentinel' if explicit else raw) and dst.stat().st_mtime_ns==stamp,(label,shape,key,explicit)
    else:
     assert run([dst]).stdout=='provider 73\n',(label,shape,key,explicit)
    if explicit:assert f.read_bytes()==raw and f.stat().st_mtime_ns==stamp
    records.append(dict(tool=label,source=shape,op=key,output=explicit,status=ret.returncode,stdout=ret.stdout,stderr=ret.stderr.strip(),same=data==raw,published=dst.stat().st_mtime_ns!=stamp))
print(json.dumps(records,indent=2))
