"""Rebuild only the three changed-source descendants on a matching 391 donor."""
import argparse,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path

p=argparse.ArgumentParser()
for n in ('sdk','repo','base','old','upstream'):p.add_argument('--'+n,required=True,type=Path)
a=p.parse_args();here=Path(__file__).resolve().parent
sdk,repo,base,old,up=[getattr(a,k).resolve() for k in ['sdk','repo','base','old','upstream']]
def git(rev,path):return subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
source='research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/literal-main/source/'
with tempfile.TemporaryDirectory(prefix='osabi-replay-') as d:
    w=Path(d);lib=w/'lean'
    shutil.copytree(base,lib)
    env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(lib))
    def run(cmd):subprocess.run(cmd,cwd=lib,env=env,check=True)
    (w/'version').write_bytes(git('39196b7d','version'))
    subprocess.run(['git','apply',here/'product.patch'],cwd=w,check=True)
    for n in ['Patchelf/CLI/FlagArgs','Patchelf/CLI/Flags','Patchelf/Main']:
        run(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
    run(['leanchecker','Patchelf.Main'])
    m=git('89f76865',source+'ModeFile.lean').decode()
    request=m[m.index('def request ('):m.index('def options (')]
    (lib/'ModeFile.lean').write_text('import Patchelf.CLI.Flags\nopen Patchelf.CLI\nnamespace ModeCommand\n'+request+'end ModeCommand\n')
    (lib/'LiteralArgs.lean').write_bytes(git('89f76865',source+'LiteralArgs.lean'))
    shutil.copy(here/'OperandLaw.lean',lib)
    for n in ['ModeFile','LiteralArgs','OperandLaw']:
        run(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
    for n in ['LiteralArgs','OperandLaw']:run(['leanchecker',n])
    run([sys.executable,here/'verify.py',repo,sdk,lib,w/'bindings.json.gz'])
    assert (w/'bindings.json.gz').read_bytes()==(here/'bindings.json.gz').read_bytes()
    run(['lean','-c',w/'generated.c','Patchelf/CLI/FlagArgs.lean'])
    generated=(w/'generated.c').read_text()
    (w/'boxed.c').write_text('\n'.join(re.search(r"LEAN_EXPORT lean_object\* l_Patchelf_CLI_"+n+r"___boxed\([^;{]*\) \{.*?\n\}\n\}",generated,re.S)[0] for n in ['readArgumentFile','processOperand'])+'\n')
    (w/'posix.c').write_bytes(git('39196b7d','lean/ffi/posix.c'))
    shutil.copy(here/'capture.c',w)
    run(['cc','-shared','-fPIC','-I',sdk/'include',w/'capture.c','-o',w/'capture.so'])
    run([sys.executable,here/'cases.py','--repo',repo,'--lean',sdk/'bin/lean','--lib',lib,'--ffi',w/'capture.so','--old',old,'--upstream',up,'--out',w/'cases.json'])
    assert (w/'cases.json').read_bytes()==(here/'cases.json').read_bytes()
