"""Recheck the 599b class chooser proof and both replacements at its public consumers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p=argparse.ArgumentParser()
for key in ['class-tier','normal-tier','sdk-bin','rc-sdk-bin','out']:
    p.add_argument('--'+key,required=True,type=Path)
a=p.parse_args()
old,normal,sdk,rc,out=[f.resolve() for f in (a.class_tier,a.normal_tier,a.sdk_bin,a.rc_sdk_bin,a.out)]
out.mkdir(exist_ok=False);here=Path(__file__).resolve().parent
ledger=json.load(gzip.open(here.parent/'599-bindings.json.gz'));roots={}
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
facts={}
for n,info in ledger.items():
    rel=Path(*n.split('.'));t=next(d for d in (old,normal) if (d/rel.with_suffix('.lean')).is_file())
    assert sha(t/rel.with_suffix('.lean'))==info['sourceSHA'],n
    for ext,h in info['facets'].items():assert sha(t/rel.with_suffix(ext))==h,(n,ext)
    roots[n]=t
def cone(n):
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n)
        for child in ledger[n]['direct']:
            if child in ledger:visit(child)
    visit(n);return seen
core=cone('ClassPublic');prior=sum(ledger[n]['physical'] for n in core)
affected={'ClassDecision'}
while True:
    bigger=affected|{n for n,row in ledger.items() if affected&set(row['direct'])}
    if bigger==affected:break
    affected=bigger
order=['ClassDecision','ClassPublic','ClassWitness','NoClassEffect']
assert affected==set(order)
def run(cmd,folder,search,binpath,log):
    env={**os.environ,'LEAN_PATH':os.pathsep.join(str(x) for x in search),'PATH':str(binpath)+os.pathsep+os.environ['PATH']}
    r=subprocess.run(cmd,cwd=folder,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (folder/log).write_bytes(r.stdout);r.check_returncode()
def compile(n,t,search,binpath):
    run([binpath/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',n+'.lean'],t,search,binpath,n+'.log')
    run([binpath/'leanchecker',n],t,search,binpath,n+'.kernel')
for tier in ['baseline','direct','replacement']:
    w=out/tier;w.mkdir();search=[w,old,normal]
    for n in order:
        shutil.copy2(roots[n]/(n+'.lean'),w)
    if tier!='baseline':
        run(['patch','-p1','--fuzz=0','-i',here/(tier+'.patch')],w,search,sdk,'patch.log')
    names=order.copy()
    if tier=='replacement':
        for n in ['StateWP','Check']:shutil.copy2(here/(n+'.lean'),w)
        names=['StateWP',*names,'Check']
    for n in names: compile(n,w,search,sdk)
    run([sdk/'lean','--run',str(here/'Imported.lean')],w,search,sdk,'imports.txt')
    added=sum(len((w/(n+'.lean')).read_bytes().splitlines())-ledger[n]['physical'] for n in order)
    if tier=='replacement':added+=len((w/'StateWP.lean').read_bytes().splitlines())
    facts[tier]={'publicPhysical':prior+added,'registeredPublicModules':len(core)+(tier=='replacement'),
                 'publicSourceSHA':sha(w/'ClassPublic.lean'),'publicOleanSHA':sha(w/'ClassPublic.olean'),
                 'classDecisionOleanSHA':sha(w/'ClassDecision.olean'),
                 'envModuleCount':len((w/'imports.txt').read_text().splitlines()),'kernels':names}
w=out/'replacement'
run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',here/'Audit.lean'],w,[w,old,normal],sdk,'audit.log')
base=set((out/'baseline/imports.txt').read_text().splitlines())
for tier in ['direct','replacement']:
    target=set((out/tier/'imports.txt').read_text().splitlines())
    facts[tier]['addedImports']=sorted(target-base)
    facts[tier]['removedImports']=sorted(base-target)
assert facts['replacement']['addedImports']==['StateWP'] and facts['direct']['addedImports']==[]
w=out/'rc';w.mkdir();shutil.copy2(here/'CurrentRC.lean',w)
compile('CurrentRC',w,[w],rc)
result={'source':'599b3eb9f277862141b622ebf01ae853291d749c','ledgerSHA':sha(here.parent/'599-bindings.json.gz'),
        'ledgerModules':len(ledger),'registeredFacets':sum(len(i['facets']) for i in ledger.values()),
        'sdk':subprocess.check_output([sdk/'lean','--version'],text=True).strip(),
        'rc':subprocess.check_output([rc/'lean','--version'],text=True).strip(),
        'checked':facts,'declarationAudit':(out/'replacement/audit.log').read_text().strip(),'axioms':(out/'replacement/Check.log').read_text().splitlines()}
(out/'verified.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
