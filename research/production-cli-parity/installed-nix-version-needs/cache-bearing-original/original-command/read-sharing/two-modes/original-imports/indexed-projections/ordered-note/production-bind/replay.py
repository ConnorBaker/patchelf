"""Compile the compared public cuts from an immutable source/facet donor. --work must be new."""
import argparse, concurrent.futures,functools,gzip,hashlib,json,os,re,subprocess
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for name in ['donor','sdk','work']:parser.add_argument('--'+name,type=Path,required=True)
args=parser.parse_args();d=args.work.resolve();d.mkdir();s=args.donor.resolve()/'src';l=args.donor.resolve()/'lib'
here=Path(__file__).resolve().parent; sdk=args.sdk.resolve()/'bin'
pins=json.loads(gzip.decompress((here/'selected.json.gz').read_bytes()))
oldFresh=set(json.loads((here/'old-fresh.json').read_text()))
old=d/'old';new=d/'new';comp=d/'compare'
for f in [old,new,comp]:f.mkdir()
def path(m):return Path(m.replace('.','/'))
def hashfile(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def compile(m,src,target,prefix):
 subprocess.run([sdk/'lean','-DwarningAsError=true','-R',src.parent,'-o',target/(m+'.olean'),src],check=True,env=dict(os.environ,LEAN_PATH=':'.join(map(str,prefix))))
def build(group,base,prefix):
 nodes=pins[group];done=set();need=set(nodes)
 while need:
  now=[m for m in sorted(need) if not set(nodes[m]['direct'])&need]
  if not now:raise ValueError('cyclic imports')
  def one(m):
   node=nodes[m]; rel=path(m).with_suffix('.lean'); src=(here/'src'/rel if group=='new' and (here/'src'/rel).exists() else s/rel)
   assert hashfile(src)==node['source'],m
   for k,expected in node['direct'].items():
    file=next(root/path(k).with_suffix('.olean') for root in prefix if (root/path(k).with_suffix('.olean')).is_file())
    assert hashfile(file)==expected,(m,k)
   obj=next((root/path(m).with_suffix('.olean') for root in prefix if (root/path(m).with_suffix('.olean')).is_file()),None)
   if (group=='old' and m in oldFresh) or (group=='new' and m in {'CacheModeGuards','CacheModeSinglePass','CacheModeCommand','CacheModeQualified','CacheModeUseful','CacheModeWitness'}) or not obj or hashfile(obj)!=node['olean']:
    if '.' in m:raise ValueError('inconsistent product donor '+m)
    compile(m,src,base,prefix);obj=base/(m+'.olean')
   assert hashfile(obj)==node['olean'],(group,m)
  with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:list(ex.map(one,now))
  need.difference_update(now);done.update(now)
build('old',old,[old,l]);build('new',new,[new,old,l])
# Name the new definitions separately so Lean can import both variants at once.
single=(here/'src/CacheModeSinglePass.lean').read_text().replace('theorem publishPair ','theorem publishPairDirect ')
command=(here/'src/CacheModeCommand.lean').read_text().replace('import CacheModeSinglePass','import ComparisonSingle\nimport CacheModeCommand').replace('def withPair ','def directWithPair ').replace('have pub := publishPair ','have pub := publishPairDirect ').split('def qualifyCommand')[0]+'end CacheFitImage.TwoMode\n'
for name,text in [('ComparisonSingle',single),('ComparisonCommand',command)]:
 src=d/(name+'.lean');src.write_text(text);compile(name,src,comp,[comp,old,l])
for name in ['Bridge','PriorVersion']:compile(name,here/'src'/(name+'.lean'),comp,[comp,old,l])
for name,roots in [('Bridge',[comp,old,l]),('CacheModeUseful',[new,old,l])]:
 subprocess.run([sdk/'leanchecker',name],cwd=roots[0],env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,roots))),check=True)
