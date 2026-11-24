"""Build the selected and qualified commands and replay the fixed-offset and relocated packages."""
import argparse
import hashlib
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile

here=Path(__file__).resolve().parent
root=here.parents[4]
base='18b26c3642f3080770eb446515201fa425719737'
digest=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()

def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--kernel',action='store_true')
    args.add_argument('--installed',action='store_true',help='also check pinned local copies of Nix hello and Conda zstd')
    args.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    flags=args.parse_args()
    with TemporaryDirectory(prefix='patchelf-qualified-package-') as tmp:
        d=Path(tmp)
        with TemporaryFile() as archive:
            subprocess.run(['git','archive',base,'editor'],cwd=root,stdout=archive,check=True)
            archive.seek(0)
            subprocess.run(['tar','xf','-'],cwd=d,stdin=archive,check=True)
        e=d/'editor'
        assert '4.36.0-rc2' in subprocess.check_output(['lean','--version'],cwd=e,text=True)
        release=runpy.run_path(str(root/'research/compact-editor/resolution-note/repeat/replay.py'))['read_release']('named-path-cache')
        subprocess.run(['lake','build','patchelf'],cwd=e,check=True)
        native=e/'.lake/build/bin/patchelf'
        assert digest(native)==release['editor_sha256']
        selected=d/'selected';shutil.copy2(native,selected)
        patch=here/'candidate.patch'
        assert digest(patch)=='b0596c220660adf0a3ecfce0a074be88a6ee928e40d7b5386d7125057ca06b31'
        subprocess.run(['patch','-s','--fuzz=0','-p1','-i',patch],cwd=e,check=True)
        subprocess.run(['lake','build','patchelf',*(release['targets'] if flags.kernel else [])],cwd=e,check=True)
        assert digest(native)=='2bf0f188a566613cfa8c2a9c61168a04c98bf5e42d3a529cc92741e8af896f98'
        upstream=d/'upstream';upstream.mkdir()
        for name in ['patchelf.cc','patchelf.h','elf.h']:
            (upstream/name).write_bytes(subprocess.check_output(['git','show','2b4b49d36b62690860414dd127f567be4f1f3208:src/'+name],cwd=root))
        cpp=upstream/'cpp'
        subprocess.run(['c++','-std=c++17','-O0','-D_FILE_OFFSET_BITS=64','patchelf.cc','-o',cpp],cwd=upstream,check=True)
        assert digest(cpp)=='682e33583613a72c85cf86cc93085e74efaaead32d197d919364a08b5c7d917a'
        result=subprocess.check_output([sys.executable,'-B',here/'controls.py',root,cpp,selected,native],text=True)
        assert result==(here/'results.log').read_text()
        print(result,end='',flush=True)
        result=subprocess.check_output([sys.executable,'-B',here/'interpreter.py',root,cpp,native],text=True)
        assert result==(here/'interpreter.log').read_text()
        print(result,end='',flush=True)
        if flags.installed:
            runpy.run_path(str(here/'installed.py'))['exercise'](root,cpp,native)
        if flags.kernel:
            work=d/'profile';work.mkdir()
            runpy.run_path(str(here/'profile.py'))['audit'](root,e/'.lake/build/lib/lean',work,flags.batteries,here/'Identity.lean')

if __name__=='__main__':
    main()
