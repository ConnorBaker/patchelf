#!/usr/bin/env python3
"""Generate benign stripped AArch64 app and two private distinct providers; no native execution."""
import argparse,hashlib,json,pathlib,platform,subprocess
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True,type=pathlib.Path);p.add_argument('--tool',required=True,type=pathlib.Path);p.add_argument('--cc',default='/usr/bin/cc');p.add_argument('--strip',default='/usr/bin/strip');a=p.parse_args();a.out=a.out.resolve();a.tool=a.tool.resolve();assert platform.machine()=='aarch64';assert hashlib.sha256(a.tool.read_bytes()).hexdigest()=='025b242ae50cf413cc510885188f7ea2c6bd814891b72fd4708bb7d2a2b91b57';a.out.mkdir(parents=True,exist_ok=False)
commands=[]
def run(args):
 r=subprocess.run([str(x)for x in args],capture_output=True,text=True,timeout=30);commands.append({'command':[str(x)for x in args],'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr});assert r.returncode==0;return r.stdout
for name,value in [('first',11),('second',22)]:
 d=a.out/name;d.mkdir();(d/'choice.c').write_text('int choice(void) { return '+str(value)+'; }\n');run([a.cc,'-shared','-fPIC','-nostdlib','-Wl,--build-id=none','-Wl,-soname,libchoice.so',d/'choice.c','-o',d/'libchoice.so']);run([a.strip,'--strip-all',d/'libchoice.so'])
(a.out/'app.c').write_text('#include <stdio.h>\nextern int choice(void);\nint main(void) { printf("choice=%d\\n",choice()); return 0; }\n')
run([a.cc,'-fPIE','-pie','-Wl,--build-id=none',a.out/'app.c','-L'+str(a.out/'first'),'-lchoice','-o',a.out/'no-path']);run([a.strip,'--strip-all',a.out/'no-path'])
(a.out/'with-rpath').write_bytes((a.out/'no-path').read_bytes());(a.out/'with-rpath').chmod(0o700)
run([a.tool,'--force-rpath','--set-rpath','$ORIGIN/first',a.out/'with-rpath'])
r={'compiler_version':run([a.cc,'--version']),'commands':commands,'request':{'RPATH':'$ORIGIN/first','runtime_LD_LIBRARY_PATH':str(a.out/'second')},'files':{str(f.relative_to(a.out)):{'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'bytes':f.stat().st_size}for f in a.out.rglob('*')if f.is_file()}}
(a.out/'generation.json').write_text(json.dumps(r,indent=2)+'\n');print(a.out/'generation.json')
