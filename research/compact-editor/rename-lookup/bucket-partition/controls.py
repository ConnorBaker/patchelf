from pathlib import Path
import hashlib
import os
import subprocess as sp
import sys
root, selected, grouped, d = map(lambda n:Path(n).resolve(),sys.argv[1:])
sys.path.insert(0,str(root/'editor/tests'))
from comparison import library, sections, run
from rename import empty_buckets,fixture,watched_hash_bytes,symbol_names
sh=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
audit_src=root/'research/compact-editor/rename-lookup/kept-pool/ordinal.c'
run(['cc','-shared','-fPIC',audit_src,'-o',d/'audit.so'])
probe=d/'lookup';run(['cc','-Wall','-Werror',root/'editor/tests/rename_lookup.c','-ldl','-o',probe])
def change(tool,src,mp,out,*flags):
 return run([tool,*flags,'--rename-dynamic-symbols',mp,'--output',out,src],ok=False)
def process(src,name,ordinal,missing):
 out=sp.run([probe,src,name,str(ordinal),missing],capture_output=True,check=True,
     env=dict(os.environ,LD_AUDIT=str(d/'audit.so')))
 ids=[int(row.split()[2]) for row in out.stderr.splitlines() if row.startswith(b'audit ')]
 assert len(ids)==3 and out.stdout.split()[:4]==[b'22',b'11',b'22',b'22']
 return ids
def section(src,kind):
 return next(s for s in sections(src.read_bytes())[2] if s[1]==kind)
def oldpool(src,out):
 rows=sections(src.read_bytes())[2]; pos,length=rows[section(src,11)[6]][4:6]
 assert src.read_bytes()[pos:pos+length]==out.read_bytes()[pos:pos+length]
for style in ('gnu','sysv','both'):
 q=d/style;q.mkdir();src=q/'source';fixture(src,style,library)
 want='new_versioned_provider'; mp=q/'map';mp.write_text(f'vapi {want}\n')
 idx=symbol_names(src,sections).index('vapi');ids=process(src,'vapi',idx,want)
 original=run([selected,'--print-needed',src]).stdout
 out=q/'out'; ref=q/'ref'
 for flags in ([],['--no-clobber-old-sections'],['--no-clobber-old-sections','--print-needed']):
  for tool,target in [(selected,ref),(grouped,out)]:
   result=change(tool,src,mp,target,*flags)
   assert result.returncode==0,(tool,result.stderr)
   assert result.stdout == (original if '--print-needed' in flags else '')
   assert process(target,want,idx,'vapi')==ids
   if '--no-clobber-old-sections' in flags:oldpool(src,target)
  assert out.read_bytes()==ref.read_bytes()
 print(style,'ordinals',ids,'final hash',sh(out),flush=True)
for tool in (selected,grouped):
 q=d/('sem-'+tool.name);q.mkdir()
 empty_buckets(tool,q,probe,library,sections,run)
 watched_hash_bytes(tool,q,library,sections,run)
 print(tool.name,'empty-buckets, retained GNU/SysV hash value and refusal',flush=True)
src=d/'gnu/source';alt=d/'overridden-label.so'
run(['objcopy','--rename-section','.gnu.hash=.package_hash',src,alt])
assert process(alt,'vapi',symbol_names(alt,sections).index('vapi'),'new_versioned_provider')==process(src,'vapi',symbol_names(src,sections).index('vapi'),'new_versioned_provider')
mp=d/'gnu/map'
for tool in (selected,grouped):
 out=d/('label-'+tool.name);out.write_bytes(b'sentinel')
 p=change(tool,alt,mp,out)
 assert p.returncode and 'named and runtime symbol lookup sections differ' in p.stderr and out.read_bytes()==b'sentinel',p
 relocated=d/('path-'+tool.name)
 run([tool,'--set-rpath','$ORIGIN/../lib','--output',relocated,alt])
 assert run([tool,'--print-rpath',relocated]).stdout.strip()=='$ORIGIN/../lib'
 assert process(relocated,'vapi',symbol_names(alt,sections).index('vapi'),'new_versioned_provider')==process(alt,'vapi',symbol_names(alt,sections).index('vapi'),'new_versioned_provider')
print('renamed section label: normal lookups retained, both rename methods refuse, actual path change succeeds',flush=True)
nix=Path(os.environ.get('NIX_LIBZ','/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1/lib/libz.so.1.3.1'))
mp=d/'nix-map';mp.write_text('zlibVersion zlibRenamed\n')
def zcall(path,name):
 return sp.check_output([sys.executable,'-c','import sys,ctypes; f=getattr(ctypes.CDLL(sys.argv[1]),sys.argv[2]); f.restype=ctypes.c_char_p; print(f().decode())',str(path),name]).strip()
print('installed',str(nix),sh(nix),zcall(nix,'zlibVersion'),flush=True)
for tool in (selected,grouped):
 out=d/('libz-'+tool.name);p=change(tool,nix,mp,out)
 assert p.returncode==0,p.stderr
 assert zcall(out,'zlibRenamed')==zcall(nix,'zlibVersion')
print('Nix zlib outputs',sh(d/('libz-'+selected.name)),sh(d/('libz-'+grouped.name)),flush=True)
assert (d/('libz-'+selected.name)).read_bytes()==(d/('libz-'+grouped.name)).read_bytes()
