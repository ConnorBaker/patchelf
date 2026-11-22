import json,os,runpy,tempfile
from pathlib import Path
s=Path(__file__).parent;r=Path('/home/connorbaker/Packages/patchelf-lean-rebased');g=runpy.run_path(str(r/'research/denotation/page-tail/soname/mixed/replay.py'));sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';lib=s/'product/lean/.lake/build/lib/lean';cli=s/'product/lean/.lake/packages/Cli/.lake/build/lib/lean'
answers=[]
for label,prefix in [('baseline',s/'base'),('candidate',str(lib)+':'+str(cli))]:
 with tempfile.TemporaryDirectory(prefix='mixed-preflight-',dir=s) as w:
  a=g['matrix'](Path(w),[sdk/'lean','--run',g['HERE']/'Run.lean'],[s/'selected'],os.environ|{'LEAN_PATH':str(prefix)})
 (s/f'mixed-{label}.json').write_text(json.dumps(a,indent=2)+'\n');answers.append(a);print(label,len(a['cases']),sum(x['code']==0 for x in a['cases']),flush=True)
a,b=answers
assert a['original']==b['original']
diff=[]
for x,y in zip(a['cases'],b['cases']):
 if x!=y:diff.append([x,y])
 if x['code']==0:assert x==y,('previous success changed',x,y)
(s/'mixed-preflight-comparison.json').write_text(json.dumps({'cases':len(a['cases']),'previousSuccessesExact':sum(x['code']==0 for x in a['cases']),'differences':diff},indent=2)+'\n');print('PASS',len(diff),flush=True)
