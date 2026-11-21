import gzip,hashlib,json,os,shutil,struct,subprocess,sys,tempfile
from pathlib import Path
from variants import fixtures
d=Path(sys.argv[1]).resolve();h=lambda b:hashlib.sha256(b).hexdigest()
cache=(d/'inputs-mips/cached').read_bytes();assert h(cache)=='e1cba0cb730904a9c39a7bdb79a4fff0b8d008de31a9b19efa5045a7465e5382'
inputs=fixtures(cache)
gold={(x['source'],x['action']):x for x in json.loads((d/'packet/phase-controls.json').read_text())}
rows={}
def guest(path,folder,pre):
 q=d/'mips/usr/bin/qemu-mipsel-static'
 sr=d/'mips/cross-mips/prefix/usr/mipsel-linux-gnu'
 args=[q,'-L',sr,'-E','LD_LIBRARY_PATH='+str(folder)]
 if pre:args+=['-E','LD_PRELOAD='+str(folder/'libfoo.so')]
 g=subprocess.run([*args,path],cwd=folder,env={'LC_ALL':'C'},capture_output=True,timeout=5)
 return [g.returncode,g.stdout.decode(errors='backslashreplace'),g.stderr.decode(errors='backslashreplace').replace(str(folder),'$PKG')]
with tempfile.TemporaryDirectory() as td:
 w=Path(td);src=w/'input';dst=w/'dest'
 for name in ('libfoo.so','libbar.so'):shutil.copy2(d/'inputs-mips'/name,w/name)
 src.write_bytes(cache);src.chmod(0o755);initial=guest(src,w,False);assert initial[0]==46,initial
 for name,b in inputs.items():
  src.write_bytes(b);src.chmod(0o755)
  cases={'changed':['--remove-needed','libfoo.so'],'absent':['--remove-needed','noSuch.so']}
  if name=='dedicated':
   cases.update({'remove-1':['--remove-needed','libc.so.6'],'remove-2':['--remove-needed','libfoo.so','--remove-needed','libc.so.6'],'print-first':['--print-needed','--remove-needed','libfoo.so'],'print-last':['--remove-needed','libfoo.so','--print-needed']})
  if name in ('erased-empty-4','erased-empty-9','ignored-info'):cases['print-first']=['--print-needed','--remove-needed','libfoo.so']
  for action,args in cases.items():
   row=rows[name+'/'+action]={'source':h(b)}
   for ed in ('previous','candidate'):
    dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
    p=subprocess.run([d/ed,*args,'--output',dst,src],capture_output=True)
    out=dst.read_bytes()
    x=row[ed]={'status':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode(),'sha':h(out),'size':len(out),'mode':oct(dst.stat().st_mode&0o777)}
    assert src.read_bytes()==b and x['mode']=='0o640'
    if p.returncode:assert out==b'SENTINEL'
    if ed=='candidate' and (name,action) in gold:
     goal=gold[name,action];assert [p.returncode,x['stderr'],h(out)]==[goal['rc'],goal['stderr'],goal['outputSHA']],(name,action,x,goal)
    if not p.returncode:
     printed=subprocess.check_output([d/ed,'--print-needed',dst]);x['needed']=printed.decode().splitlines()
     if action=='absent': assert out==b
     if action!='absent':
      shoff=struct.unpack_from('<I',out,32)[0];x['cache-section-type']=struct.unpack_from('<I',out,shoff+40*40+4)[0]
      x['cacheRecordZero']=not any(out[0x30000:0x30048]);assert x['cache-section-type']==0 and x['cacheRecordZero']
     if name in ('dedicated','ignored-info') and action in ('changed','absent'):
      ex=w/'run';ex.write_bytes(out);ex.chmod(0o755)
      x['guest']=guest(ex,w,False);x['preloadedGuest']=guest(ex,w,True)
    if action.startswith('print'):assert x['stdout']=='libfoo.so\nlibc.so.6\n'
 (d/'cache.json').write_text(json.dumps({'originalGuest':initial,'rows':rows},sort_keys=True,indent=2))
