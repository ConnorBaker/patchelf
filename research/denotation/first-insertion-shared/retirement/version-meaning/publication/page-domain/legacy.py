"""Elaborate the prior-placement comparison against the authenticated tag and the completed new editor."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[6]
TAG='22c7383239b521b2f0cdf249ddb52704761bcda5'

def check(editor,work):
    sdk=os.environ.get('LEAN_SDK_BIN',str(Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin'))
    lib=Path('.lake/build/lib/lean')
    env=os.environ|dict(PATH=sdk+':'+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,[work,editor/lib,editor/'proofs'/lib,editor/'proofs/.lake/packages/batteries'/lib])))
    frozen=subprocess.check_output(['git','show',TAG+':editor/Editor/FirstRunpath.lean'],cwd=ROOT,text=True)
    (work/'Tagged.lean').write_text(frozen.replace('FirstRunpath','TaggedFirst').replace('CallbackSource','TaggedSource'))
    shutil.copyfile(HERE/'Legacy.lean',work/'Legacy.lean')
    for name in ('Tagged','Legacy'):
        subprocess.run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=work,env=env,check=True)
    subprocess.run(['leanchecker','--fresh','Legacy'],cwd=work,env=env,check=True)

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-legacy-layout-') as w:
        check(Path(sys.argv[1]).resolve(),Path(w))
