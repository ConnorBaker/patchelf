"""Build only the client and hook. Inputs: repository, SDK bin, 508 VM prefix, guest recovery kit, upstream binary."""
import argparse,io,json,os,shutil,subprocess,sys,tarfile,tempfile
from pathlib import Path
from hashlib import sha256
H=Path(__file__).resolve().parent
P='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/'
def run():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['repo','sdk','prefix','recovery','upstream']:ap.add_argument(k,type=lambda x:Path(x).resolve())
    ap.add_argument('--winner-prefix',type=lambda x:Path(x).resolve())
    a=ap.parse_args()
    assert sha256(a.upstream.read_bytes()).hexdigest()=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    def git(name):return subprocess.check_output(['git','-C',a.repo,'show','3cdde85c47:'+P+name])
    with tempfile.TemporaryDirectory() as td:
        w=Path(td);l=w/'kit/cross-i386/prefix/usr/i686-linux-gnu/lib'
        env={**os.environ,'LEAN_PATH':str(a.prefix),'PATH':str(a.sdk)+os.pathsep+os.environ['PATH']}
        def cmd(*args,**kwargs):return subprocess.check_output(args,cwd=w,env=env,**kwargs)
        libs=['ld-linux.so.2','libc.so.6','crt1.o','crti.o','crtn.o']
        paths=['usr/bin/qemu-i386-static']+['cross-i386/prefix/usr/i686-linux-gnu/lib/'+n for n in libs]
        cmd(sys.executable,a.recovery/'recover.py',w/'kit',*paths)
        origins=json.loads(git('runtime-provenance.json'))
        for n in paths:assert sha256((w/'kit'/n).read_bytes()).hexdigest()==origins[n]['sha256']
        with tarfile.open(fileobj=io.BytesIO(git('fixtures.tar.gz'))) as archive:
            for n in ['libfoo.so','libbar.so']:(w/n).write_bytes(archive.extractfile('lld/'+n).read())
        for n in ['client.c','hook.c','alternatives.py','guests.py']:shutil.copyfile(H/n,w/n)
        cmd(a.sdk/'clang','--target=i386-linux-gnu','-m32','-Os','-fno-pie','-fno-asynchronous-unwind-tables','-c','client.c','-o','client.o')
        cmd(a.sdk/'ld.lld','-m','elf_i386','--image-base=0x8000000','--dynamic-linker=/lib/ld-linux.so.2','-z','max-page-size=0x1000',l/'crt1.o',l/'crti.o','client.o',l/'libc.so.6',l/'crtn.o','-o','client')
        rel=cmd('readelf','-rW','client',text=True)
        got=next(r.split()[0] for r in rel.splitlines() if 'R_386_GLOB_DAT' in r and '__gmon_start__' in r)
        cmd(a.sdk/'clang','--target=i386-linux-gnu','-Os','-fPIC','-DTARGET_GOT=0x'+got,'-c','hook.c','-o','hook.o')
        cmd(a.sdk/'ld.lld','-m','elf_i386','-shared','-soname','libhook.so','hook.o',l/'libc.so.6','-o','libhook.so')
        assert cmd(a.sdk/'lean',H/'Run.lean',text=True).strip()=='0'
        cmd(a.sdk/'lean',H/'Read.lean')
        assert (w/'selected').read_bytes()==(w/'compact').read_bytes()
        if a.winner_prefix:
            earlier=env['LEAN_PATH'];env['LEAN_PATH']=str(a.winner_prefix)+':'+earlier
            assert cmd(a.sdk/'lean',H/'Qualified.lean',text=True).strip()=='source-qualified exact output 4088'
            env['LEAN_PATH']=earlier
        cmd(a.upstream,'--add-needed','libfoo.so','--output','upstream','client')
        cmd(sys.executable,'alternatives.py')
        for n in ['compact','sparse','mirror','gnu-only','sysv-only']:(w/n).chmod(0o755)
        assert cmd(a.sdk/'lean',H/'Observers.lean')==(H/'observers.log').read_bytes()
        assert json.loads(cmd(sys.executable,'guests.py'))==json.loads((H/'guests.json').read_bytes())
        print('PASS 508 Main, both checked layouts, four file observers, three independent alternatives and 56 guest calls')
if __name__=='__main__':run()
