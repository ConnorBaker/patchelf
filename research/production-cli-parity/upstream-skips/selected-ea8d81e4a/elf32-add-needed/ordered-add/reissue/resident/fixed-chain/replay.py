"""Replay the fixed-address public chain from its verified, warm joined normal and proof parents."""
import argparse,gzip,hashlib,json,os,shutil,subprocess as sp,tarfile,tempfile
from pathlib import Path
a=argparse.ArgumentParser(description=__doc__)
a.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
a.add_argument('prefix',nargs='+',type=Path,help='joined product and upper source/facet directories, in resolution order')
args=a.parse_args();sdk=args.sdk.resolve();dirs=[p.resolve() for p in args.prefix]
here=Path(__file__).resolve().parent;rank=here.parents[2];org=rank.parent
repo=sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
get=lambda ref:sp.check_output(['git','-C',repo,'show',ref])
r=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
changed={'BaseRead','ReissuePublic','FixedChain'}
with tempfile.TemporaryDirectory(prefix='reissue-fixed-chain-') as temp:
 w=Path(temp);p=w/'parent';u=w/'upper';data=w/'data';p.mkdir();u.mkdir();data.mkdir()
 env=os.environ|{'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'LEAN_PATH':str(u)+os.pathsep+str(p)}
 for n,v in r.items():
  rel=Path(*n.split('.'));base=p if n not in changed else u;(base/rel).parent.mkdir(parents=True,exist_ok=True)
  for k,h in {'.lean':v['source'],**v['facets']}.items():
   if n in changed and k!='.lean':continue
   f=rel.with_suffix(k);src=here/f if n in changed else next(d/f for d in dirs if (d/f).is_file())
   assert sha(src)==h,(n,k);shutil.copyfile(src,base/f)
 for n in ['BaseRead','ReissuePublic','FixedChain']:
  sp.run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=u,env=env,check=True)
  for k,h in r[n]['facets'].items():assert sha(u/(n+k))==h,(n,k)
 audit=w/'audit.py';audit.write_bytes(get('a76f3d404:'+rank.relative_to(repo).as_posix()+'/original/roster.py'))
 sp.run(['python3',audit,sdk,w/'fresh.gz','Patchelf.Main','FixedChain'],cwd=w,env=env,check=True)
 assert json.loads(gzip.decompress((w/'fresh.gz').read_bytes()))==r
 sp.run([sdk/'leanchecker','FixedChain'],cwd=w,env=env,check=True)
 with tarfile.open(org/'fixtures.tar.gz') as t:(data/'ordinary').write_bytes(t.extractfile('lld/ordinary').read())
 for n in ['add-needed-anchor','add-needed-anchor-stripped']:
  (data/n).write_bytes(gzip.decompress(get('5fe0a594a2e6322f00c12fc67972ce1f726b1345:lean/tests/fixtures/'+n+'.elf.gz')))
 sp.run([sdk/'lean',here/'FirstThree.lean'],cwd=w,env=env,stdout=sp.DEVNULL,check=True)
 expected=json.loads((here.parent/'min-guest.json').read_bytes())
 for f in (w/'series').iterdir():assert sha(f)==expected[f.name][1],f.name
 assert sp.check_output([sdk/'lean',here/'ChainCases.lean'],cwd=w,env=env)==(here/'cases.log').read_bytes()
 print('PASS nine normal publications, original elected bound, two externally supplied bounds, kernel and complete bindings.')
