"""Predict qualified ordinary files, then distinguish the named and shutdown arrays on the same image."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
inner = runpy.run_path(str(HERE/"inner.py"))
fixture = runpy.run_path(str(HERE.parent/"same-file.py"))
retirement = runpy.run_path(str(HERE.parents[1]/"replay.py"))
sha = fixture["sha"]


def check(work, factored, virgin):
    original = virgin/"vexe-lld"
    emitted = json.loads((HERE.parent/"same-file.json").read_text())["cases"]["callback"]["sha256"]
    effects = json.loads((HERE/"callback-effect/native.json").read_text())
    assert sha(original) == effects["vexe-lld"]["sha256"]
    env = inner["environment"](factored)
    old = virgin/"editor/.lake/build/bin/patchelf"
    new = factored/"editor/.lake/build/bin/patchelf"
    assert sha(old) == fixture["joint"]["pin"]["native"]
    assert sha(new) == "94b03edb1ee59225bbf207f808a6a987a5bff1f5880518c64af242ebf326260e"
    answers = {}
    comparison = {}
    for name,path in [("official",fixture["h"]["REQUEST"]),("2098","R"*2098),("2099","R"*2099)]:
        (work/"request").write_bytes(path.encode())
        prediction = work/("offer-"+name)
        run = subprocess.run(["lean",HERE/"Predict.lean"],env=env|{"CALLBACK_INPUT":str(original),
            "CALLBACK_PATH":str(work/"request"),"CALLBACK_OUT":str(prediction)},capture_output=True,text=True,check=True)
        other = work/("historical-offer-"+name)
        checked = subprocess.run(["lean",HERE/"Predict.lean"],env=inner["environment"](virgin)|{"CALLBACK_INPUT":str(original),
            "CALLBACK_PATH":str(work/"request"),"CALLBACK_OUT":str(other)},capture_output=True,text=True,check=True)
        assert checked.stdout == run.stdout and other.exists() == prediction.exists()
        if other.exists():
            assert sha(other) == sha(prediction)
        native = {}
        for tag,exe in [("historical",old),("factored",new)]:
            file = work/(tag+"-"+name)
            shutil.copy2(original,file)
            cmd = subprocess.run([exe,"--set-rpath",path,file],capture_output=True)
            native[tag] = {"exit":cmd.returncode,"file":sha(file),"stderr":cmd.stderr.decode()}
            assert (cmd.returncode==0) == prediction.exists()
            assert sha(file) == (sha(prediction) if prediction.exists() else sha(original))
        assert native["historical"] == native["factored"]
        answers[name] = {"path_bytes":len(path.encode()),"path_sha256":hashlib.sha256(path.encode()).hexdigest(),
            "geometry":run.stdout.strip(),"predicted":sha(prediction) if prediction.exists() else None,"native":native}
    out=work/"offer-official"
    assert sha(out) == emitted
    for tag,record in effects.items():
        if tag == "vexe-lld": file = original
        elif tag == "callback": file = out
        else:
            file = work/tag
            data = bytearray(out.read_bytes())
            offset = int(record["changed_file_offset"],16)
            assert data[offset] == 16
            data[offset] = 8
            file.write_bytes(data)
        assert sha(file) == record["sha256"]
        words = subprocess.run(["lean",HERE/"ReadArrays.lean"],check=True,env=env|{"CALLBACK_INPUT":str(file)},
                               capture_output=True,text=True).stdout.strip().split(" ",6)
        named_pos,named_va,named_len,pos,va,size = map(int,words[:6])
        assert (named_pos,named_va) == (pos,va)
        assert (named_len,size) == ((8,8) if tag=="vexe-lld" else (record.get("section_size",16),record.get("dynamic_size",16)))
        assert words[6] == ("[2164912]" if tag=="vexe-lld" else "[]")
        comparison[tag]={"sha256":sha(file),"named":[named_pos,named_va,named_len],
                         "loader":[pos,va,size],"legacy":json.loads(words[6])}
    cost = {name:retirement["h"]["cost"](exe) for name,exe in [("historical",old),("factored",new)]}
    proof = [factored/(s+".lean") for s in ["Storage","JointWords","Field","ExportView","RootPath","CallbackPlan","CallbackSource"]]
    return dict(native={name:row["sha256"] for name,row in cost.items()},
                original=sha(original),cases=answers,arrays=comparison,
                released={name:[row["lines"]["total"],row["source_bytes"]["total"]] for name,row in cost.items()},
                historical_plan=[len((virgin/"CallbackPlan.lean").read_bytes().splitlines()),(virgin/"CallbackPlan.lean").stat().st_size],
                extra_inner={p.name:[len(p.read_bytes().splitlines()),p.stat().st_size] for p in proof})


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-callback-source-check-") as td:
        work=Path(td)
        if len(sys.argv)==3:
            factored,virgin=(Path(x).resolve(strict=True) for x in sys.argv[1:])
        else:
            assert len(sys.argv)==1
            virgin=work/"virgin"; virgin.mkdir()
            factored=work/"factored"; factored.mkdir()
            fixture["h"]["sources"](virgin)
            j=fixture["joint"]
            j["package"]["build_pinned"](virgin,j["pin"]["source"])
            files=factored/"sources"; files.mkdir()
            runpy.run_path(str(HERE/"SourcePlan.py"))["product"](virgin/"sources/FirstRunpath.lean",files/"FirstRunpath.lean")
            shutil.copyfile(virgin/"sources/entry.patch",files/"entry.patch")
            j["package"]["source"]["build"](factored,files)
            for build,split in [(virgin,False),(factored,True)]:
                subprocess.run([sys.executable,"-B",retirement["meaning"]/"audit.py",build/"editor"],check=True,
                               stdout=sys.stderr)
                inner["compile"](build,split)
        print(json.dumps(check(work,factored,virgin),sort_keys=True,indent=2))
