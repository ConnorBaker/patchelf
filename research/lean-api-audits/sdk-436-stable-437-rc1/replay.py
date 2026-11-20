"""Compile current caller bridges and rerun the existing PrefixTree negative."""
from pathlib import Path
import argparse,hashlib,json,subprocess
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--sdk',type=Path,action='append',required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--project',type=Path,help='repository containing existing byte-prefix packet')
a=p.parse_args();a.out.mkdir();here=Path(__file__).resolve().parent;repo=a.project or here.parents[2]
lookup=repo/'research/lean-api-audits/byte-prefix-lookup/Lookup.lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
sources=['Lean/Data/PrefixTree.lean','Std/Do/PredTrans.lean','Std/Do/WP/Basic.lean','Std/Do/Triple/Basic.lean','Init/Data/Range/Polymorphic/NatLemmas.lean','Init/Data/Iterators/Lemmas/Consumers/Loop.lean','Std/Data/Iterators/Lemmas/Producers/Range.lean']
res=[]
for sdk in a.sdk:
 sdk=sdk.resolve();lean=sdk/'bin/lean';name=sdk.name
 version=subprocess.check_output([lean,'--version'],text=True).strip()
 row={'sdk':name,'version':version,'lean_sha256':sha(lean),'sources':{s:sha(sdk/'src/lean'/s) for s in sources},'probe_sources':{'Consumers.lean':sha(here/'Consumers.lean'),'existing Lookup.lean':sha(lookup)}}
 for key,args in [('prefix',['--run',lookup]),('consumer',['-DwarningAsError=true',here/'Consumers.lean'])]:
  r=subprocess.run([lean,*args],capture_output=True,text=True);row[key]={'rc':r.returncode,'stdout':r.stdout,'stderr':r.stderr};assert r.returncode==0,(version,key,row[key])
 assert '[255, 2, 4]: lookup=none, declared=some 1' in row['prefix']['stdout']
 res.append(row)
(a.out/'results.json').write_text(json.dumps(res,indent=2)+'\n')
print([(r['sdk'],r['prefix']['rc'],r['consumer']['rc']) for r in res])
