"""Compare the added row-only offer under both actual registered dispatch orders."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
parent=runpy.run_path(str(HERE.parents[1]/'replay.py'))


def outcomes(sdk,tiers,work):
    src=parent['fixtures'](work/'files')
    meta=json.loads((parent['SCHEDULE'].parent/'installed-provider.json').read_bytes())['results']['original']
    z=Path(meta['registered'])/'libz.so.1'
    sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
    assert sha(z)==meta['sha256']
    repeated=re.findall(r'\(RUNPATH\).*?\[(.*?)\]',subprocess.check_output(['readelf','-d',z],text=True))[0]
    window=0x400000
    cases=[('repeat-low',z,repeated,'@absent-key@',0,255,'plain'),('repeat-31',z,repeated,'@absent-key@',31,255,'plain')]
    for n,addr,bits in [('row-448',448,0),('bit-448',448,22),('kept-neighbor',449,0),('outside',368,255)]:
        cases.append((n,src,'sampled',parent['KEY'],window+addr,bits,'preserve'))
    cases.append(('prior-fitting',work/'files/plain.so',parent['WANTED'],parent['KEY'],461,0,'plain'))
    def one(item):
        name,paths=item
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        rows={}
        for n,f,tx,key,va,mask,flag in cases:
            dest=work/(name+n);dest.write_bytes(b'KEEP')
            pr=subprocess.run([sdk/'lean','-DwarningAsError=true','--run',HERE/'RowCases.lean',flag,f,dest,tx,key,str(va),str(mask)],
                              env=env,cwd=work,capture_output=True,text=True)
            b=dest.read_bytes()
            rows[n]=dict(status=pr.returncode,offerAndContext=pr.stdout.strip(),error=pr.stderr.strip(),
                         sha256=sha(dest),size=len(b),prior=b==f.read_bytes(),sentinel=b==b'KEEP')
        return name,rows
    with ThreadPoolExecutor(max_workers=3) as pool: return dict(pool.map(one,tiers.items()))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('sdk',type=Path)
    p.add_argument('checked');p.add_argument('joint');p.add_argument('precommit')
    p.add_argument('--report',type=Path);a=p.parse_args()
    paths={k:[Path(t).resolve() for t in getattr(a,k).split(os.pathsep)] for k in ['checked','joint','precommit']}
    with tempfile.TemporaryDirectory(prefix='center-rows-') as d: rows=outcomes(a.sdk.resolve(),paths,Path(d))
    if a.report: a.report.write_text(json.dumps(rows,indent=2)+'\n')
    else: assert rows==json.loads((HERE/'controls.json').read_bytes())
    print('21 public SET and no-clobber outcomes')
