"""Exercise a warning-bearing guest and the existing version-table compatibility errors."""
import json,hashlib,struct,sys,tempfile,shutil,subprocess,os
from pathlib import Path
d=Path(sys.argv[1]);r={};h=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as td:
 w=Path(td);src=w/'source';dst=w/'output'
 lib=w/'rt/lib';lib.mkdir(parents=True);(w/'libs').mkdir()
 shutil.copy2(d/'usr/i686-linux-gnu/lib/ld-linux.so.2',lib)
 shutil.copy2(d/'usr/i686-linux-gnu/lib/libc.so.6',w/'libs')
 for name in ['startup-equal','startup-changing','unnamed-1','unnamed-12']:
  if name.startswith('unnamed'):
   b=bytearray((d/'inputs/versioned').read_bytes());sh=struct.unpack_from('<I',b,32)[0];i=int(name.split('-')[1]);struct.pack_into('<I',b,sh+i*40,0); text='$ORIGIN/libs'
  else:b=(d/'witness'/name).read_bytes();text=''
  src.write_bytes(b);src.chmod(0o755);record=r[name]={'source':h(b)}
  for force in (False,True):
   for k in ('previous','candidate'):
    dst.write_bytes(b'SENTINEL');dst.chmod(0o750)
    p=subprocess.run([d/k,*(['--force-rpath']if force else []),'--set-rpath',text,'--output',dst,src],capture_output=True)
    result={'status':p.returncode,'stderr':p.stderr.decode(),'stdout':p.stdout.decode(),'file':h(dst.read_bytes())}
    if name.startswith('unnamed'):
     assert p.returncode==0 and result['stderr']==f'warning: symbol table entry refers to an unnamed section (index {i}); section reference preserved\n'
     g=subprocess.run([d/'usr/bin/qemu-i386-static','-L',lib.parent,'-E','LD_DEBUG=libs',dst],capture_output=True,env={'LC_ALL':'C'})
     result['guest']=[g.returncode,g.stdout.decode(),('calling init: '+str(w/'libs/libc.so.6')).encode() in g.stderr]
     assert result['guest']==[0,'Hello world\n',True]
    elif p.returncode:assert dst.read_bytes()==b'SENTINEL'
    record[f'{force}-{k}']=result
 veto=bytearray((d/'witness/startup-J').read_bytes());sh=struct.unpack_from('<I',veto,32)[0];struct.pack_into('<I',veto,sh+40,0)
 src.write_bytes(veto)
 absent=w/'never-published'
 for mode,args in [('missing',['--output',absent]),('in-place',[])]:
  p=subprocess.run([d/'candidate','--set-rpath','$ORIGIN/libs',*args,src],capture_output=True)
  assert p.returncode==1 and p.stdout==b'' and p.stderr==b'patchelf: auxiliary count or link differs\n'
  assert not absent.exists() and src.read_bytes()==veto
  r['refusal-'+mode]={'source':h(veto),'postSource':h(src.read_bytes()),'created':absent.exists(),'status':p.returncode,'stderr':p.stderr.decode()}
 (d/'diagnostics.json').write_text(json.dumps(r,sort_keys=True,indent=2))
