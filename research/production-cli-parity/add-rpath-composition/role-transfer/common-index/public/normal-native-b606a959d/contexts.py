from paired import *
import runpy
area=r/'research/production-cli-parity/add-rpath-composition'
f=area/'checked-set-retry/cases.py';code=f.read_text()
code=code.replace("('trial',[lean,'--run',main])","('trial',[lean])").replace("q=run([lean,'--run',main,","q=run([lean,").replace("[lean,'--load-dynlib='+str(ffi),'--run',main]","[lean]")
# A successor may add useful results beyond f64. Record comparisons; the old conditioned equalities are summarized separately.
condition="if name=='path' or any(k in flags for k in ['--set-soname','--set-os-abi','--print-rpath']): assert line['previous']==line['trial']"
assert code.count(condition)==1;code=code.replace(condition,"if False: pass")
base=load(area/'checked-set-retry/cases.json.gz')
sp.run([sys.executable,'-B','-c',code,r,d/'focus',ed,'unused',selected,kit.REFERENCE,'unused'],check=True,stdout=(d/'focus.json').open('w'))
rows=load(d/'focus.json');put('ordinary.json.gz',rows)
cwd=runpy.run_path(str(area/'package.py'));cwd['PINNED']['candidate']=suite.digest(ed)
res=cwd['run']({'upstream':kit.REFERENCE,'lean':selected,'candidate':ed});put('cwd.json.gz',res)
