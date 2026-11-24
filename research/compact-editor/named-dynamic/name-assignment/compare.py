from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import tempfile

parser = argparse.ArgumentParser(description="Compare whole name edits, file bytes, errors and a relocated GNU package.")
parser.add_argument("editors", nargs="+", type=Path)
args = parser.parse_args()
editors = [p.resolve() for p in args.editors]
assert len(editors) >= 2
R = Path(__file__).resolve().parents[4]
def sha(b): return hashlib.sha256(b).hexdigest()
def run(*argv,src=None): return subprocess.run(argv,input=src,capture_output=True)
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp); os.chdir(w)
    def cc(*args,code): run('cc',*args,'-x','c','-',src=code.encode()).check_returncode()
    body='int package_value(void){return 37;}'
    cc('-shared','-fPIC','-Wl,-soname,old.so,-rpath,/store/old','-o','old.so',code=body)
    cc('-shared','-fPIC','-o','absent.so',code=body)
    for name in ['void.c','phdr-corruption.ld']:
        (w/name).write_bytes(subprocess.check_output(['git','-C',R,'show','2b4b49d36:tests/'+name]))
    run('cc','-O2','-nostdlib','-shared','-Wl,-Tphdr-corruption.ld','void.c','-o','section.so').check_returncode()
    (w/'nul').write_bytes(b'/foo\x00tail')
    tests = [('first-soname','absent.so',['--print-soname','--set-soname','new.so']),
      ('first-rpath','absent.so',['--print-rpath','--set-rpath','/foo']),
      ('first-rpath-term','section.so',['--print-rpath','--set-rpath','/foo']),
      ('change-soname','old.so',['--print-soname','--set-soname','new.so']),
      ('change-role','old.so',['--force-rpath','--print-rpath','--set-rpath','/foo']),
      ('first-empty','absent.so',['--set-soname','']),
      ('same','old.so',['--set-soname','old.so']),('no-match','old.so',['--replace-needed','nothere.so','new.so']),
      ('repeated-needed','absent.so',['--add-needed','a.so','--add-needed','b.so','--add-needed','a.so']),
      ('both','absent.so',['--set-soname','new.so','--set-rpath','/other']),
      ('changed-then-added','old.so',['--set-soname','new.so','--add-needed','a.so']),
      ('first-nul','absent.so',['--print-rpath','--set-rpath','@nul']),
      ('changed-nul','old.so',['--print-rpath','--set-rpath','@nul']),
      ('first-soname-nul','absent.so',['--print-soname','--set-soname','@nul']),
      ('second-fails-retain-first-error','section.so',['--print-rpath','--set-rpath','@nul'])]
    for desc,src,args in tests:
        results=[]
        for e in editors:
            out=w/'dest'
            out.write_bytes(b'unchanged')
            result=run(e,*args,'--output',out,src)
            b=out.read_bytes()
            if result.returncode: assert b == b'unchanged'
            fresh=run(e,'--print-soname','--print-rpath','--print-needed',out) if not result.returncode else result
            guest=None
            if not result.returncode and desc in ('first-soname','change-soname','both'):
                stage, installed = w/'build-package', w/'installed-package'
                stage.mkdir()
                (stage/'new.so').write_bytes(b)
                run('cc','-x','c','-','-x','none',stage/'new.so','-Wl,-rpath,$ORIGIN','-o',stage/'guest',
                    src=b'extern int package_value(void);int main(void){return package_value();}').check_returncode()
                stage.rename(installed)
                guest=subprocess.run([installed/'guest'],env={'LC_ALL':'C'}).returncode
                (installed/'new.so').unlink()
                assert subprocess.run([installed/'guest'],env={'LC_ALL':'C'},capture_output=True).returncode != 37
                (installed/'guest').unlink()
                installed.rmdir()
                assert guest==37, guest
            results.append((result.returncode,result.stdout,result.stderr,sha(b),fresh.returncode,fresh.stdout,fresh.stderr,guest))
        assert len(set(results))==1,(desc,results)
        print(desc,results[0])
