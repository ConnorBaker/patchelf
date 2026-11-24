"""Replay the already recorded conda-build default file requests on the freshly linked recipe."""
import gzip,json,os,subprocess as sp,sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'editor/proofs/Slot.lean').is_file())
FITTING=ROOT/'research/compact-editor/shared-path-inventory/fitting-private/acquisition/publication'
receipt=FITTING/'source-case/two-requests/resident/operand-source/direct-product/validation/package-clients.json.gz'

def check(editor,d):
    prior=json.load(gzip.open(receipt))
    native=editor/'.lake/build/bin/patchelf'
    p=d/('p'*(254-len(os.fsencode(d))))
    sp.run(['sh',HERE.parent/'conda-post/build.sh'],check=True,env=dict(os.environ,PREFIX=str(p)))
    calls=prior['conda_build']['outcomes']['default']['editor_calls']
    app=Path('bin/condaanswer');library=Path('lib/libcondaanswer.so.1')
    by={f.name:f for f in (app,library)};results={}
    for *argv,name in calls:
        f=p/by[name]
        if argv[0]=='--print-rpath':
            results[name]={'has_original_path':bool(sp.check_output([native,*argv,f]).strip())}
            continue
        env=dict(os.environ,FIT_ELF=str(f),FIT_PATH=argv[2],FIT_RESULT=str(d/'predicted'))
        pred=sp.run(['lake','env','lean',FITTING/'source-case/Probe.lean'],cwd=editor/'proofs',env=env,check=True,capture_output=True,text=True)
        sp.run([native,*argv,f],check=True)
        assert sp.check_output([native,'--print-rpath',f]).decode().strip()==argv[2]
        results[name].update(argv=argv,qualifier=pred.stdout.strip())
    assert sp.run([p/app]).returncode==73
    moved=d/'moved';p.rename(moved)
    assert sp.run([moved/app],cwd='/').returncode==73
    (moved/library).unlink();miss=sp.run([moved/app],cwd='/',capture_output=True)
    assert miss.returncode==127 and library.name.encode() in miss.stderr
    return dict(calls=results,before_move=73,after_move=73,after_withdrawal=127)

if __name__=='__main__':
    os.environ.pop('LEAN_PATH',None)
    with TemporaryDirectory(prefix='conda-elf-qualifier-') as t:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(t)),indent=2))
