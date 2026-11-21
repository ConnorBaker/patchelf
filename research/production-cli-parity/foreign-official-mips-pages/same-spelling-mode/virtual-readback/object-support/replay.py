"""Recheck the five research leaves, actual kernel result, and original source controls."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
p=argparse.ArgumentParser()
for name in ('sdk','capture-lib','product-lib','packages','special'):p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent;sdk=a.sdk.resolve()
reg=json.loads(gzip.decompress((here/'objects-ledger.json.gz').read_bytes()))
order=['ModeVirtualFrame','ModeObjectRows','ModeObjectMeta','ModeObjectValues','ModeObjectCapture']
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='mips-object-source-') as tmp:
    w=Path(tmp);libs=[w,a.capture_lib.resolve(),a.product_lib.resolve()]
    env=dict(os.environ,PATH=str(sdk/'bin')+os.pathsep+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,libs)))
    def run(cmd,**opts):return subprocess.check_output(cmd,env=env,cwd=w,text=True,**opts)
    for n,row in reg.items():
        if n in order:continue
        f=Path(*n.split('.')).with_suffix('.olean')
        assert sha(next(s/f for s in libs if (s/f).is_file()))==row['olean'],n
    for n in order:
        src=w/(n+'.lean');shutil.copy(here/'source'/src.name,src);assert sha(src)==reg[n]['source']
        got={}
        for dep in run([sdk/'bin/lean','--deps',src]).splitlines():
            d=Path(dep)
            if d.is_relative_to(sdk/'lib/lean'):continue
            key=next('.'.join(d.relative_to(s).with_suffix('').parts) for s in libs if d.is_relative_to(s));got[key]=sha(d)
        assert got==reg[n]['imports'],n
        print(run([sdk/'bin/lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean']),end='')
        assert sha(w/(n+'.olean'))==reg[n]['olean'],n
    run([sdk/'bin/leanchecker','ModeObjectCapture'])
    names=['free.elf','occupied.elf','provider.elf.occupied','provider.elf.prepared','cache','split-different','split-order','two-active','watch-high','watch-low']
    paths=[(a.packages if i<4 else a.special).resolve()/n for i,n in enumerate(names)]
    run(['python3',here/'object_fixture.py',paths[0],w]);paths+=[w/'object-low.elf',w/'object-high.elf']
    hashes=json.loads((here/'fixtures.json').read_text())
    for f in paths:assert sha(f)==hashes[f.name],f
    for driver,log in [('ModeObjectCases','final-cases.log'),('ModeObjectAudit','audit.log'),('ModeSplitRead','split.log')]:
        env.update(MIPS_OBJECT_CASES=os.pathsep.join(map(str,paths if driver=='ModeObjectCases' else paths[-2:])),MIPS_OBJECT_FREE=str(paths[0]))
        script=w/(driver+'.lean');shutil.copy(here/script.name,script)
        result=run([sdk/'bin/lean','-DwarningAsError=true',script]);assert result==(here/log).read_text(),driver
    print('Five fresh research facets match; kernel and all 24 source cases, two independent audits, five split reads passed.')
