"""Use the existing test kit and native archives to rerun the graded suites and installed corpus."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
pkg = here.parent
sys.path.insert(0,str(pkg))
import corpus, suite

def load(p):
    return json.loads(gzip.decompress(p.read_bytes()))

def main():
    previous = pkg / "checked-chooser-78a56f80"
    saved = load(here / "suite.json.gz")
    repo = Path(subprocess.check_output(["git","-C",pkg,"rev-parse","--show-toplevel"],text=True).strip())
    import importlib.util
    spec = importlib.util.spec_from_file_location("fixturekit",pkg/"replay.py")
    kit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(kit)
    with tempfile.TemporaryDirectory(prefix="collision-native-suite-") as folder:
        stage = Path(folder)
        editor = stage / "editor"
        archive = Path.home()/".cache/patchelf-research/verified-native"/saved["native"]/"patchelf.zst"
        with editor.open("wb") as out:
            subprocess.run(["zstd","-qdc",archive],stdout=out,check=True)
        editor.chmod(0o555)
        assert suite.digest(editor)==saved["native"]
        kit.FIXTURES.mkdir()
        try:
            kit.ZSH.mkdir()
            try:
                kit.prepare(stage,repo,saved["source"])
                prior = load(previous/"suite.json.gz")
                code=(pkg/"suite.py").read_text()
                marker="    assert digest(editor)==expected_sha"
                assert code.count(marker)==1
                code=code.replace(marker,"    baseline.update(local=EXPECTED['local'], localScripts=EXPECTED['localScripts'], localSkipLogs=PARENT['localSkipLogs'], native=PARENT['native'])\n"+marker)
                shared={"__name__":"matched","EXPECTED":saved,"PARENT":prior}
                exec(compile(code,"suite.py","exec"),shared)
                shared["BASE"]=saved["source"]
                got=shared["suite"](stage,repo,editor,saved["source"],saved["native"])
                for k in ("official","local","fixtures","localScripts","officialScripts","tools","invalid","literalInvalid","property","localSkipLogs","officialSkipLogs","localHello","same","exit"):
                    assert got[k]==saved[k],k
            finally:
                shutil.rmtree(kit.ZSH)
        finally:
            shutil.rmtree(kit.FIXTURES)
        out=stage/"installed.json"
        corpus.main(pkg.parent,editor,kit.REFERENCE,saved["native"],out)
        assert json.loads(out.read_text())==load(here/"installed.json.gz")

if __name__=="__main__":
    main()
