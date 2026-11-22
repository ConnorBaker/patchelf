"""Inspect every declaration in the changed files without combining conflicting executable main declarations."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
TEMPLATE=(HERE.parents[3]/'returned-file/Audit.lean').read_text()
def audit(sdk,tier,names):
    def one(name):
        with tempfile.TemporaryDirectory(prefix='center-trust-') as tmp:
            f=Path(tmp)/'Audit.lean'
            s=TEMPLATE.replace('import Applied','import '+name).replace('for (n,_)','for (n,info)')
            s=s.replace('      let extra', '      if info.isUnsafe then throwError "unsafe {n}"\n      let extra')
            f.write_text(re.sub(r'^  let ns := .*$', '  let ns := [`'+name+']', s, flags=re.M))
            env = dict(os.environ,LEAN_PATH=str(tier),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
            msg = subprocess.check_output([sdk/'lean','-DwarningAsError=true',f],env=env,text=True)
            return name,int(re.search(r'(\d+) declarations, standard axioms',msg)[1])
    with ThreadPoolExecutor(max_workers=3) as pool:return dict(pool.map(one,names))

if __name__=='__main__':
    sdk,domain,boundary,joint,pre=map(lambda s:Path(s).resolve(),sys.argv[1:6])
    owned=json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))['checked']['rebuilt']
    result={'domain':audit(sdk,domain,list(owned)+['Previous','CenterLaws']),'boundary':audit(sdk,boundary,['Run']),
            'joint':audit(sdk,joint,['WindowPolicy','Run','PriorChoice','JointLaws','AcceptedOffer']),
            'precommit':audit(sdk,pre,['Apply','WindowPolicy','Run','PriorChoice','JointLaws','AcceptedOffer'])}
    if len(sys.argv)>6: Path(sys.argv[6]).write_text(json.dumps(result,indent=2)+'\n')
    else: assert result==json.loads((HERE/'audit.json').read_bytes())
    print({k:sum(rows.values()) for k,rows in result.items()})
