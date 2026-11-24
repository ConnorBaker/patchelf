from pathlib import Path
import sys,hashlib,shutil,subprocess as sp, json,struct,os
from fixtures import packages as pkg
w=Path.cwd();root=w/'fixtures'
sys.path.insert(0,str(w/'editor/tests'))
from named_paths import independent_pool
from comparison import sections
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def cmd(exe,path,op,pr=False):return sp.run([exe,*(['--print-soname'] if pr else []),'--set-soname',op,path],capture_output=True)
cases={}
for m in ['mirror','dynamic','version','all','fixed','agrees','disagrees','etype','nix','conda']:
  if m in ['mirror','dynamic','version','all','fixed']:src=pkg.build(root,m)
  else:
    d=root/m;d.mkdir();src=d/'original.so'
    if m in ['nix','conda']:
      origin={'nix':'/nix/store/3v2w5hdrpzwx3w8svda35lyrq9jwqbc8-zlib-1.3.2/lib/libz.so.1.3.2','conda':'/home/connorbaker/.mamba/envs/handheld/lib/libzstd.so.1.5.7'}[m];shutil.copyfile(origin,src)
    else:
      original=root/'dynamic'/'original.so';pool=pkg.decode(original)[0]; src.write_bytes(independent_pool(original.read_bytes(),pool.replace(b'client.so',b'shared.so').replace(b'libanswer.so',b'libanswer.so' if m=='agrees' else b'libqnswer.so'),sections) if m!='etype' else original.read_bytes()[:16]+bytes([2,0])+original.read_bytes()[18:])
      for lib in ['libold.so','libanswer.so']:shutil.copyfile(original.parent/lib,d/lib)
  target={'nix':'zlibVersion','conda':'ZSTD_versionString'}.get(m,'libanswer.so')
  old={'nix':b'libz.so.1','conda':b'libzstd.so.1','agrees':b'shared.so','disagrees':b'shared.so'}.get(m,b'client.so')
  if m=='etype':old=b''
  win=m not in ['disagrees','fixed','etype']
  observed=[]
  for exe in [w/'prior',w/'editor/.lake/build/bin/patchelf']:
    for pr in [False,True]:
      dst=src.parent/'actual.so';shutil.copyfile(src,dst);res=cmd(exe,dst,target,pr)
      assert res.stdout==(old+b'\n' if pr and old else b''),(m,res)
      assert (res.returncode==0)==(win or m=='etype'),(m,res)
      assert (sha(dst)!=sha(src))==win
      seen=(res.returncode,res.stdout.hex(),res.stderr.decode(),sha(dst));observed.append(seen)
  assert observed[:2]==observed[2:]
  result={'original':sha(src),'name':target,'calls':observed,'previous_named':old.decode(),'changed':win}
  if m in ['mirror','dynamic','version','all','fixed','agrees','disagrees']:
    result['indices']=[pkg.decode(x)[1]['soname'][0] for x in (src,dst)]
    result['loaded']=[pkg.process(x) for x in (src,dst)]
    assert result['loaded'][0]==result['loaded'][1] and result['loaded'][0][0]==17
  if m in ['nix','conda']:
    result['loaded']=[sp.check_output([sys.executable,'-c','import ctypes,sys;l=ctypes.CDLL(sys.argv[1]);f=l[sys.argv[2]];f.restype=ctypes.c_char_p;print(f().decode())',x,target],text=True).strip() for x in (src,dst)]
    assert result['loaded'][0]==result['loaded'][1]
  cases[m]=result;print(m, result.get('indices'), result.get('loaded'),flush=True)
(root/'observed.json').write_text(json.dumps(cases,indent=2)+'\n')
