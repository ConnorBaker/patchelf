"""Independent native commands and byte readers; VM references are compared separately."""
from pathlib import Path
import ast,hashlib,json,os,shutil,struct,subprocess as sp,time
D=Path(__file__).resolve().parent
h=lambda b:hashlib.sha256(b).hexdigest()
# Reuse the independently decoded linked/mapped/name/version reader verbatim.
s=ast.parse((D/'packet/mixed.py').read_text());node=next(x for x in s.body if isinstance(x,ast.FunctionDef) and x.name=='observe');exec(compile(ast.Module(body=[node],type_ignores=[]),'observe','exec'))
editors={'candidate':D/'native'}
labels=['single','duplicate','single-equal','occupied-equal','held-equal','both-b','busy','allbusy','dynbusy','hold4'];res={'editors':{n:h(p.read_bytes()) for n,p in editors.items()},'sources':{},'cases':{}}
vm=json.loads((D/'vm-outputs.json').read_text())
root=D/'located-native';root.mkdir()
for label in labels:
 src=D/'located'/label;original=src.read_bytes();res['sources'][label]={'sha256':h(original),'size':len(original),'reads':observe(original)}
 for editor,exe in editors.items():
  sub=root/editor;sub.mkdir(exist_ok=True);shutil.copyfile(src,sub/label)
  for name in ['VER_2','a']:
   for order in ['path-first','provider-first']:
    dst=sub/(label+'-'+name+'.actual'+('' if order=='path-first' else '.reverse'));dst.write_bytes(b'sentinel');dst.chmod(0o640);os.utime(dst,ns=(1000000000,1000000000))
    path=['--set-rpath','$ORIGIN/a'];replace=['--replace-needed','libchoice.so',name];opts=path+replace if order=='path-first' else replace+path
    t=time.monotonic();r=sp.run([exe,*opts,'--output',dst,src],capture_output=True);elapsed=time.monotonic()-t;b=dst.read_bytes();st=dst.stat();key='/'.join([label,name,editor,order])
    q={'status':r.returncode,'stdout':r.stdout.decode('utf8','replace'),'stderr':r.stderr.decode('utf8','replace'),'elapsed_seconds':elapsed,'sha256':h(b),'size':len(b),'mode':oct(st.st_mode&0o777),'mtime_ns':st.st_mtime_ns,'source_unchanged':src.read_bytes()==original}
    assert q['source_unchanged']
    if r.returncode:q['untouched']=b==b'sentinel' and st.st_mtime_ns==1000000000 and st.st_mode&0o777==0o640;assert q['untouched'],key
    else:q['reads']=observe(b)
    if editor=='candidate':q['matches_VM_complete_digest']=h(b)==vm[label+'-'+name+'.actual'];assert q['matches_VM_complete_digest'],key
    res['cases'][key]=q
 for name in ['VER_2','a']:
  for editor in editors:
   a=res['cases']['/'.join([label,name,editor,'path-first'])];b=res['cases']['/'.join([label,name,editor,'provider-first'])]
   assert (a['status'],a['sha256'],a['stderr'])==(b['status'],b['sha256'],b['stderr']),(label,name,editor)
(D/'located-native.json').write_text(json.dumps(res,sort_keys=True,indent=2)+'\n')
print('PASS',len(res['cases']),'native commands, all sources preserved, candidate complete-byte comparisons separate from VM proof receipt')

import gzip
old=json.load(gzip.open(D/'located-baseline.json.gz'))
assert old['editors']['candidate']==h((D/'previous').read_bytes())
for name,row in res['sources'].items():assert row['sha256']==old['sources'][name]['sha256']
for ed,prior in [('selectedeff95','candidate'),('prior4f','prior4f'),('upstream','upstream')]:
 refpath=D/'previous' if ed=='selectedeff95' else D/'prior4f' if ed=='prior4f' else Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
 assert h(refpath.read_bytes())==old['editors'][prior]
 res['editors'][ed]=old['editors'][prior]
 for key,v in old['cases'].items():
  label,name,editor,order=key.split('/')
  if editor!=prior:continue
  row=dict(v);row['reference_reused']=True;row['reference_receipt']='29365e810 native-eff95d10/located-native.json.gz';row['executed_here']=False
  res['cases']['/'.join([label,name,ed,order])]=row
res['execution']={'fresh_native_commands':40,'reused_reference_records':120,'reason':'Exact source/request and editor binary hashes match frozen eff95 campaign; only actual candidate commands repeated.'}
for key,v in res['cases'].items():
 if key.split('/')[2]=='candidate':v['executed_here']=True
(D/'located-native.json').write_text(json.dumps(res,sort_keys=True,indent=2)+'\n')
print('PASS 40 actual candidate normal commands,120 digest-matched reference records reused explicitly')
