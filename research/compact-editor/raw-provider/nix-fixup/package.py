from pathlib import Path
import hashlib,os,shutil,subprocess,sys,struct
s=Path(sys.argv[1]).resolve(); dst=s/'pack';dst.mkdir(); live=dst/'winner';rival=dst/'rival';missing=dst/'missing'
ref=Path((s/'reference').read_text().strip());lean=s/'editor/.lake/build/bin/patchelf'
def build(a,text):
 subprocess.run(['cc','-shared','-fPIC','-nostdlib',*a],input=text.encode(),check=True)
def provider(dir,value):
 dir.mkdir(parents=True);build(['-Wl,--build-id=none,-soname,libfit.so','-x','c','-','-o',dir/'libfit.so'],f'int answer(void){{return {value};}}')
def run(file,env=None):
 p=subprocess.run([sys.executable,'-c','import ctypes,sys;dll=ctypes.CDLL(sys.argv[1]);print(dll.bound())',file],env={**os.environ,**(env or {})},capture_output=True)
 return int(p.stdout) if p.returncode==0 else 'missing'
def path(file):
 return subprocess.check_output([ref,'--print-rpath',file]).strip().decode()
def role(file):
 t=subprocess.check_output(['readelf','-d',file],text=True)
 return 'RUNPATH' if '(RUNPATH)' in t else 'RPATH'
provider(live,31);provider(rival,73)
old=':'.join(map(str,[missing,live,rival,'$ORIGIN/../fallback']));new=str(live)+':$ORIGIN/../fallback'
for mode in ['RUNPATH','RPATH']:
 name=dst/(mode+'.so')
 build(['-Wl,--build-id=none,'+('--enable-new-dtags' if mode=='RUNPATH' else '--disable-new-dtags')+',-rpath,'+old,'-x','c','-','-x','none','-L'+str(live),'-lfit','-o',name],'extern int answer(void); int bound(void){return answer();}')
 for editor,ed in [('cpp',ref),('lean',lean)]:
  pkg=dst/(mode+'-'+editor);(pkg/'lib').mkdir(parents=True)
  active=pkg/'lib/engine.so';shutil.copy2(name,active);os.utime(active,(1000000000,1000000000));provider(pkg/'fallback',89)
  assert run(active)==31
  env={'LD_LIBRARY_PATH':str(rival)};before=run(active,env);assert before==(73 if mode=='RUNPATH' else 31)
  tool=dst/(mode+'-'+editor+'-tools');tool.mkdir()
  (tool/'patchelf').write_text('#!/bin/sh\nprintf "%s\\n" "$@" >> "$TRACE"\n"$PATCH" "$@"\nrc=$?\nprintf "status %s\\n" "$rc" >> "$TRACE"\nexit "$rc"\n')
  (tool/'patchelf').chmod(0o755)
  tr=tool/'syscalls';argv=tool/'args';output=subprocess.run(['strace','-f','-qq','-s','300','-e','trace=%file','-o',tr,
    'bash','-c','source "$1/predicate.sh"; source "$1/hook.sh"; prefix="$2"; eval "${fixupOutputHooks[0]}"','sh',s,pkg],env=dict(os.environ,PATH=str(tool)+':'+os.environ['PATH'],TRACE=str(argv),PATCH=str(ed)),check=True,capture_output=True)
  assert argv.read_text().splitlines()==['--shrink-rpath',str(active),'status 0','--shrink-rpath',str(pkg/'fallback/libfit.so'),'status 0'] or set(argv.read_text().splitlines())=={'--shrink-rpath',str(active),str(pkg/'fallback/libfit.so'),'status 0'}
  calls=tr.read_text().splitlines(); get=lambda f:[line for line in calls if '"'+str(f)+'"' in line]
  unavailable=get(missing/'libfit.so');chosen=get(live/'libfit.so');competing=get(rival/'libfit.so')
  assert unavailable and any('ENOENT' in x for x in unavailable) and chosen and not competing
  assert path(active)==new and role(active)=='RUNPATH' and active.stat().st_mtime!=1000000000;after=run(active,env);assert after==73
  os.utime(active,(1000000000,1000000000));moved=dst/('moved-'+pkg.name);pkg.rename(moved);active=moved/'lib/engine.so';assert run(active)==31
  saved=live/'withdrawn';(live/'libfit.so').rename(saved);assert run(active)==89
  backing=moved/'fallback/libfit.so';backing.rename(moved/'fallback/withdrawn');assert run(active)=='missing';saved.rename(live/'libfit.so')
  print(mode,editor,'argv=bare', 'opens=ENOENT,hit,skipped','env winner',before,after,'after move/withdraw',31,89,'missing',flush=True)
  bare=active.read_bytes()
  if editor=='lean':
   explicit=dst/(mode+'-explicit.so');subprocess.run([ed,'--set-rpath',new,'--output',explicit,name],check=True);assert explicit.read_bytes()==bare
   forced=dst/(mode+'-forced.so');subprocess.run([ed,'--force-rpath','--shrink-rpath','--output',forced,name],check=True);assert role(forced)=='RPATH' and run(forced,env)==31
   (dst/'target').write_text(new)
# A readable non-provider at the first candidate produces a real editor error.
# The setup hook ignores it and continues with the source untouched.
missing.mkdir();(missing/'libfit.so').write_bytes(b'other package data\n')
masked=dst/'masked';masked.mkdir();src=masked/'engine.so';shutil.copy2(dst/'RUNPATH.so',src);os.utime(src,(1000000000,1000000000));before=src.read_bytes()
for ed in [ref,lean]:
 tool=dst/'RUNPATH-lean-tools';trace=tool/('mask-'+ed.name+('-lean' if ed==lean else '-ref'))
 proc=subprocess.run(['bash','-c','source "$1/predicate.sh"; source "$1/hook.sh"; prefix="$2"; eval "${fixupOutputHooks[0]}"','sh',s,masked],
    env=dict(os.environ,PATH=str(tool)+':'+os.environ['PATH'],TRACE=str(trace),PATCH=str(ed)),capture_output=True)
 assert proc.returncode==0
 print(('lean' if ed==lean else 'cpp'),'malformed first candidate hook=',proc.returncode,'editor=',trace.read_text().splitlines()[-1],'bytes changed=',src.read_bytes()!=before,'mtime changed=',src.stat().st_mtime!=1000000000,proc.stderr.decode().strip(),flush=True)
 if ed==lean: assert trace.read_text().splitlines()[-1]=='status 1' and src.read_bytes()==before and src.stat().st_mtime==1000000000
 else: src.write_bytes(before);os.utime(src,(1000000000,1000000000))
(missing/'libfit.so').unlink()
