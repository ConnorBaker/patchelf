"""Exercise normal commands on an upstream program and the paired fixed-table fixtures."""
import gzip,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
d,r=map(Path,sys.argv[1:]);h=lambda b:hashlib.sha256(b).hexdigest()
gap=r/'research/production-cli-parity/nix-occupied-version-slot/interior-application/table-placement/original-gap'
info=json.loads((gap/'controls.json').read_bytes());raw=gzip.decompress((gap/'fixtures.bin.gz').read_bytes())
def shape(b):
 ph,sh=struct.unpack_from('<QQ',b,32);ps,pn,ss,sn=struct.unpack_from('<4H',b,54)
 entries=[struct.unpack_from('<IIQQQQQQ',b,ph+i*ps) for i in range(pn)]
 return {'bytes':len(b),'phoff':ph,'shoff':sh,'programs':pn,'phdr':[list(p) for p in entries if p[0]==6],
         'loads':[list(p) for p in entries if p[0]==1]}
def run(key,src,args):
 before=src.read_bytes();edit='--set-rpath' in args or '--remove-rpath' in args
 row={'key':key,'source':h(before),'original':shape(before),'argv':args}
 for ed in ('previous','candidate'):
  out=src.parent/'dest';out.write_bytes(b'watch-destination');out.chmod(0o750)
  p=subprocess.run([d/ed,*args,*(['--output',out] if edit else []),src],capture_output=True);b=out.read_bytes()
  y=row[ed]={'rc':p.returncode,'stdout':p.stdout.hex(),'stderr':p.stderr.decode(),'size':len(b),'sha':h(b)}
  assert src.read_bytes()==before and out.stat().st_mode&0o777==0o750
  if edit and p.returncode==0:
   y['layout']=shape(b);y['print']=subprocess.check_output([d/ed,'--print-rpath',out]).hex()
  else:assert b==b'watch-destination'
 assert row['previous']==row['candidate'],key
 return row
with tempfile.TemporaryDirectory() as td:
 w=Path(td);src=w/'source';src.write_bytes((d/'up/tests/no-rpath-prebuild/no-rpath-amd64').read_bytes())
 commands=[('print',['--print-rpath']),('set',['--set-rpath','$ORIGIN/libs']),('force',['--force-rpath','--set-rpath','$ORIGIN/libs']),('empty',['--set-rpath','']),('pg',['--page-size','4096','--set-rpath','$ORIGIN/libs']),('long',['--set-rpath','/package/'+'p'*256]),('print-needed',['--print-needed']),('remove',['--remove-rpath'])]
 results=[run(name,src,args) for name,args in commands]
 pos=0
 for i,case in enumerate(info):
  n=case['bytes'];b=raw[pos:pos+n];pos+=n;assert h(b)==case['source'];src.write_bytes(b)
  for force in (False,True):
   results.append(run(f'gap-{i}-{force}',src,(['--force-rpath']if force else [])+['--set-rpath','/lib/'+'z'*200]))
 assert pos==len(raw)
 (d/'growth.json').write_text(json.dumps(results,sort_keys=True,indent=2))
