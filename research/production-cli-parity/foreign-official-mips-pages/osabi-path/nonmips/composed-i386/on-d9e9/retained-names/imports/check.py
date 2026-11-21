"""Exercise the grouped command and its two independently elected import views."""
import argparse, hashlib, importlib.util, json, os, struct, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("lean", type=Path)
    parser.add_argument("lib", type=Path)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    lean, lib = args.lean.resolve(), args.lib.resolve()
    cases = load(HERE.parent.parent / "cases.py", "cases")
    inputs = load(HERE.parent / "pool-users/generate.py", "inputs")
    results = {}
    with tempfile.TemporaryDirectory() as scratch:
        w = Path(scratch)
        (w / "Driver.lean").write_text("import Patchelf.Main\n")
        cases.sources(w)
        original = (w / "i386").read_bytes()
        for kind in ["indexed", "weak", "file", "aux", "unused"]:
            for short in [False, True] if kind in ["indexed","unused"] else [False]:
                name = kind + ("-short" if short else "")
                b = bytearray(inputs.case(original, kind))
                if short:
                    directory = struct.unpack_from("<I", b, 32)[0]
                    section = directory + 6 * 40
                    assert struct.unpack_from("<I", b, section + 4)[0] == 11
                    struct.pack_into("<I", b, section + 20, 16)
                (w/name).write_bytes(b)
                argv = ["--set-os-abi","linux","--force-rpath","--set-rpath",".6"]
                status, stdout, stderr, out = cases.run(lean,lib,w,argv,name)
                observation = subprocess.check_output([lean,"--run",HERE/"Observe.lean",name],cwd=w,
                    env=dict(os.environ,LEAN_PATH=str(lib)),text=True)
                results[name] = dict(status=status, stderr=stderr, stdout=stdout, output=out,
                    observations=observation.strip(), source=hashlib.sha256(b).hexdigest())
        gold=json.loads((HERE.parent.parent.parent/"results.json").read_bytes())["guarded"]
        for key,argv,src in cases.operations():
            code,printed,error,out=cases.run(lean,lib,w,argv,src)
            assert (printed+f"STATUS {code}\n",error,out)==(cases.sections(gold["stdout"])[key],cases.sections(gold["stderr"])[key],gold["outputs"][key]), (key,error)
    for name,r in results.items():
        print(name,r["status"],r["stderr"].strip(),r["observations"],flush=True)
        ok=name.startswith("unused")
        assert r["status"]==int(not ok) and r["output"]["sentinel"]!=ok
        if not ok: assert r["stderr"]=="patchelf: path edit changes an i386 relocated import\n"
    dest=HERE/"results.json"
    if args.record: dest.write_text(json.dumps(results,indent=2)+"\n")
    else: assert json.loads(dest.read_bytes())==results

if __name__=="__main__":main()
