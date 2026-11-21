from pathlib import Path
import tempfile,subprocess as sp,shutil,json,os
D=Path(__file__).parent;q=D/'guestkit/usr/bin/qemu-i386-static';loader=D/'guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2';res={}
with tempfile.TemporaryDirectory(prefix='eff95-native-guest-') as t:
 root=Path(t);w=root/'initial';w.mkdir();(w/'lib').mkdir();shutil.copyfile(loader,w/'lib/ld-linux.so.2');(w/'lib/ld-linux.so.2').chmod(0o755)
 for x in ['a','b']:(w/x).mkdir()
 for place in ['initial','moved']:
  if place=='moved':shutil.move(w,root/'moved');w=root/'moved'
  for name in ['versym','equal','disjoint']:
   for edit,file in [('original',D/'retention'/name),('candidate',D/'retention-native/candidate'/(name+'.path-first'))]+([] if name=='versym' else [('previous',D/'retention-native/previous'/(name+'.path-first'))]):
    app=w/'app';shutil.copyfile(file,app);app.chmod(0o755)
    for cfg in ['both','new-only','old-only']:
     for sub in ['a','b']:
      for path,body,on in [('libchoice.so','old.so',cfg!='new-only'),('VER_2','both.so',cfg!='old-only')]:
       f=w/sub/path;f.unlink(missing_ok=True)
       if on:shutil.copyfile(D/'pkg'/body,f)
     for eager in [False,True]:
      rr=sp.run([q,'-L',w,*(['-E','LD_BIND_NOW=1']if eager else []),app],cwd=w,env={'PATH':'/usr/bin:/bin','LC_ALL':'C'},capture_output=True);k='/'.join([place,name,edit,cfg,'eager'if eager else'lazy']);res[k]={'status':rr.returncode,'stdout':rr.stdout.decode(errors='replace'),'stderr':rr.stderr.decode(errors='replace').replace(str(w),'<package>')}
      expect=(127 if cfg=='new-only' else 35) if edit=='original' else (127 if cfg=='old-only' else 88)
      assert rr.returncode==expect,(k,rr.returncode,rr.stderr)
(D/'retention-guests.json').write_text(json.dumps(res,indent=2)+'\n');print('PASS',len(res),'actual native-output guest invocations, original35 edited88 provider-withdrawal127, initial and moved packages')
