"""Check ordinary query selection, output publication, side options and output bytes."""
from pathlib import Path
import argparse,hashlib,json,subprocess
p=argparse.ArgumentParser()
for k in ('cli','decoys','debugFile','sectionOnly','noname','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir(exist_ok=False)
def sha(b):return hashlib.sha256(b).hexdigest()
def run(args):r=subprocess.run(args,capture_output=True,timeout=30);return [r.returncode,r.stdout.hex(),r.stderr.decode(errors='replace')]
rs={}
for k,src in [('debug',a.debugFile),*[(f.name,f) for f in sorted(a.sectionOnly.iterdir()) if f.is_file()],('stored',a.decoys/'decoy1541/set'),('removed',a.decoys/'decoy1541/remove')]:
 before=src.read_bytes();r=rs[k]={}
 for tag,extra in [('plain',[]),('rawModifier',['--allowed-rpath-prefixes',b'/\xff:/\xef\xbf\xbd']),('dest',['--output',a.out/(k+'.out')])]:
  d=a.out/(k+'.out')
  if tag=='dest':d.write_bytes(b'sentinel')
  r[tag]=run([a.cli,'--print-rpath',*extra,src])
  if tag=='dest':r['outputMatchesInput']=d.read_bytes()==before;r['failureKeptSentinel']=d.read_bytes()==b'sentinel'
 assert src.read_bytes()==before
for f in sorted(a.noname.glob('*.o')):
 rs['abi-'+f.name]={'printStack':run([a.cli,'--print-execstack',f])}
(a.out/'results.json').write_text(json.dumps(rs,indent=2)+'\n')
