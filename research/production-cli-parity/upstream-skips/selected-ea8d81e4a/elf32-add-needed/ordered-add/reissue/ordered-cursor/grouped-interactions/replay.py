"""Grouped dependency algebra through actual Main and both compiled restart views."""
import hashlib, importlib.util, json, os, shutil, struct, subprocess, sys
from pathlib import Path
D=Path(__file__).parent
sys.path.insert(0,str(D))
spec=importlib.util.spec_from_file_location('anchor',D/'add-needed-anchor.py')
reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
Image=reader.Image
cases=[
 ('remove-add-foo',['--remove-needed','libfoo.so','--add-needed','libfoo.so']),
 ('remove-add-libc',['--remove-needed','libc.so.6','--add-needed','libc.so.6']),
 ('remove-foo-replace-missing',['--remove-needed','libfoo.so','--replace-needed','libfoo.so','libbar.so']),
 ('remove-foo-replace-bar',['--remove-needed','libfoo.so','--replace-needed','libbar.so','libfoo.so']),
 ('remove-bar-replace-foo',['--remove-needed','libbar.so','--replace-needed','libfoo.so','libbar.so']),
 ('remove-replace-absent',['--remove-needed','absent.so','--replace-needed','absent.so','libfoo.so']),
 ('remove-replace-add-foo',['--remove-needed','libfoo.so','--replace-needed','libfoo.so','libbar.so','--add-needed','libfoo.so']),
 ('add-replace-remove-foo',['--add-needed','libfoo.so','--replace-needed','libfoo.so','libbar.so','--remove-needed','libfoo.so']),
]
def goal(args,old):
 removed=set();replaced={};added=set();i=0
 while i<len(args):
  flag,name=args[i:i+2];i+=2
  if flag=='--remove-needed':removed.add(name)
  elif flag=='--replace-needed':replaced[name]=args[i];i+=1
  else:assert flag=='--add-needed';added.add(name)
 return sorted(added)+[replaced.get(n,n) for n in old if n not in removed]
def names(image,va):
 try:return [s.decode() for s in image.names(va)]
 except (AssertionError,IndexError,UnicodeError) as e:return {'error':type(e).__name__+':'+str(e)}
def main():
 mode=sys.argv[1];out=D/('out-'+mode);out.mkdir(exist_ok=False)
 tool=str(D/('vm-cli' if mode=='a75' else 'native')) if mode!='upstream' else str(Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf')
 kit=D/'kit';libs=kit/'cross-i386/prefix/usr/i686-linux-gnu/lib';q=kit/'usr/bin/qemu-i386-static'
 providers=out/'providers';providers.mkdir()
 for n in ['libfoo.so','libbar.so']:shutil.copy2(D/'data'/n,providers/n)
 results=[];old=['libbar.so','libfoo.so','libc.so.6']
 for fixture in ['add-needed-anchor.2','add-needed-anchor-stripped.2']:
  source=D/'data'/fixture;b=source.read_bytes();image=Image(b);anchor=struct.unpack('<I',image.mapped(0x08001492,4))[0]
  assert names(image,anchor)==old
  for label,args in cases:
   wanted=goal(args,old);dest=out/(fixture+'-'+label);dest.write_bytes(b'SENTINEL');dest.chmod(0o640)
   r=subprocess.run([tool,*args,'--output',str(dest),str(source)],capture_output=True,text=True,errors='backslashreplace')
   assert source.read_bytes()==b,'source modified'
   row={'fixture':fixture,'mode':mode,'case':label,'argv':args,'expected':wanted,'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'source_sha256':hashlib.sha256(b).hexdigest()}
   if r.returncode:
    assert dest.read_bytes()==b'SENTINEL' and dest.stat().st_mode&0o777==0o640
    row['sentinel_preserved']=True;results.append(row);continue
   outbytes=dest.read_bytes();view=Image(outbytes);current=next(p[2] for p in view.programs if p[0]==2)
   row.update(sha256=hashlib.sha256(outbytes).hexdigest(),fixed=names(view,anchor),runtime=names(view,current))
   row['both_requested']=row['fixed']==wanted and row['runtime']==wanted
   row['guests']=[]
   expected='_DYNAMIC'+''.join(' '+s for s in wanted)+'\nPT_DYNAMIC'+''.join(' '+s for s in wanted)+'\n'
   for eager in [False,True]:
    env={'LC_ALL':'C','PATH':os.defpath}
    if eager:env['LD_BIND_NOW']='1'
    g=subprocess.run([str(q),str(libs/'ld-linux.so.2'),'--inhibit-cache','--library-path',str(providers)+':'+str(libs),str(dest)],env=env,capture_output=True,text=True,errors='backslashreplace',timeout=10)
    row['guests'].append({'eager':eager,'status':g.returncode,'stdout':g.stdout,'stderr':g.stderr,'both_requested':g.returncode==0 and g.stdout==expected})
   assert dest.stat().st_mode&0o777==0o640
   results.append(row)
 (out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
 print(json.dumps({'mode':mode,'commands':len(results),'refusals':sum(r['status']!=0 for r in results),'incorrect_success':sum(r['status']==0 and not r['both_requested'] for r in results),'correct_success':sum(r.get('both_requested',False) for r in results)}))
if __name__=='__main__':main()
