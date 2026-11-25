"""Build both realizations and their counters from frozen sources and replay the observations."""
import io
import json
import os
import runpy
import shutil
import subprocess
import tarfile
from pathlib import Path
from tempfile import TemporaryDirectory
from variants import instrument, render

HERE=Path(__file__).resolve().parent
checks=runpy.run_path(str(HERE/"measure.py"))
native=checks["reference"]["native"]
root=checks["reference"]["prior"]["ROOT"]
sdk=checks["reference"]["h"]["SDK"]


def build(w):
    with tarfile.open(fileobj=io.BytesIO(subprocess.check_output(["git","-C",root,"archive","84afd1654","editor"]))) as t:
        t.extractall(w,filter="data")
    for patch in [HERE.parent/"observed-writes/candidate.patch", HERE/"projected.patch"]:
        subprocess.run(["patch","-s","-p1","-i",patch],cwd=w,check=True)
    editor=w/"editor"
    main=editor/"Editor/FirstRunpath.lean"
    projected=main.read_text()
    realized=render(projected)
    expected=json.loads((HERE/"cost.json").read_text())["subjects"]
    for name,src in [("projected",projected),("render",realized),("projected-metrics",instrument(projected,True)),
                     ("render-metrics",instrument(realized,False))]:
        main.write_text(src)
        subprocess.run(["lake","build","patchelf"],cwd=editor,check=True,stdout=subprocess.DEVNULL,
                       env=os.environ | {"PATH":f"{sdk}:{os.environ['PATH']}"})
        shutil.copy2(editor/".lake/build/bin/patchelf",w/name)
        assert checks["digest"](w/name)==expected[name],name


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-gap-native-") as scratch:
        w=Path(scratch)
        build(w)
        source=w/"readers"
        source.mkdir()
        assert native(source,w/"projected") == json.loads((HERE/"native.json").read_text())
        measures=w/"counts"
        measures.mkdir()
        now=checks["measure"](measures,w)
        before=json.loads((HERE/"cost.json").read_text())
        for data in (now,before):
            for case in data["cases"].values():
                for role in case.values():
                    del role["times_ms"],role["median_ms"]
        assert now==before
        print("All four native digests, eleven public observations and deterministic byte-work counters reproduced.")
