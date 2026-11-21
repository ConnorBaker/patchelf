"""Compare the move's actual native AArch64 code using the one original 027b executable."""
import argparse,hashlib,os,shutil,signal,subprocess as sp,sys,tempfile,time
from pathlib import Path
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('sdk',type=Path,help='Lean 4.29.1 bin');p.add_argument('lower',type=Path)
p.add_argument('native',type=Path,help='original 027b native or .zst');p.add_argument('--raw-seconds',type=int,default=15)
p.add_argument('--zstd',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7')
a=p.parse_args();sdk=a.sdk.resolve();src=a.zstd.resolve()
with tempfile.TemporaryDirectory(prefix='native-pool-timing-') as tmp:
    d=Path(tmp);exe=d/'native'
    if a.native.suffix=='.zst':
        with exe.open('wb') as f:sp.run(['zstd','-qdc',a.native],stdout=f,check=True)
    else:shutil.copyfile(a.native,exe)
    exe.chmod(0o700)
    assert hashlib.sha256(exe.read_bytes()).hexdigest()=='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
    assert hashlib.sha256(src.read_bytes()).hexdigest()=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
    env=os.environ|{'LEAN_PATH':f'{d}:{a.lower.resolve()}'}
    def run(*args):sp.run(args,cwd=d,env=env,check=True)
    shutil.copyfile(here/'License.lean',d/'License.lean')
    run(sdk/'lean','-DwarningAsError=true','-c','License.c','License.lean')
    run('cc','-O3','-fPIC','-I'+str(sdk.parent/'include'),'-c','License.c','-o','Cheap.o')
    run(sys.executable,here/'shim.py');run('cc','-fPIC','-shared','Cheap.o','shims.c','shims.S','-o','libcheap.so')
    raw=(here/'native.gdb').read_text()
    fast=raw.replace('break *lp_patchelf','set environment LD_PRELOAD '+str(d/'libcheap.so')+'\nbreak *lp_patchelf',1)
    fast=fast.replace('start=time.monotonic()',"""class Redirect(gdb.Breakpoint):
 def stop(self):
  gdb.execute('set $pc = l_LicenseTrial_write')
  self.enabled=False
  return False
hook=Redirect('*lp_patchelf_Patchelf_Elf_ClassView_DynamicRows_write')
start=time.monotonic()""")
    for name,script,limit in [('original',raw,a.raw_seconds),('specialized',fast,60)]:
        g=d/(name+'.gdb');g.write_text(script);out=d/(name+'.so')
        proc=sp.Popen(['gdb','-nx','-q','-batch','-x',g,'--args',exe,'--output',out,'--force-rpath','--set-rpath','$ORIGIN/../lib',src],
            cwd=d,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,start_new_session=True)
        try:
            log=proc.communicate(timeout=limit)[0].decode()
        except sp.TimeoutExpired:
            os.killpg(proc.pid,signal.SIGKILL);log=proc.communicate()[0].decode()
            assert name=='original' and 'Temporary breakpoint 2 at ' in log
            print('Original still executing at debugger-process timeout',limit);continue
        assert proc.returncode==0 and 'result constructor tag 1' in log,log
        print(name,next(line for line in log.splitlines() if line.startswith('native move seconds')))
        assert hashlib.sha256(out.read_bytes()).hexdigest()=='c4127cd01cd9d5b1167fabfc7dd5dec3cada18e3b33aaf8dbbd39d3924cc3d28'
