"""Run the original-file certificate and real registered command on independently rebuilt packages."""
import argparse
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CROSSED = runpy.run_path(str(HERE/"crossed-sections.py"))
HIGH = runpy.run_path(str(HERE/"roster-boundary.py"))
CACHE = CROSSED["CACHE"]
from native import fixtures, digest, loader


def run(lean, selective):
    repo = Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    sha = CROSSED["BOUNDARY"]["NATIVE_SHA"]
    with tempfile.TemporaryDirectory(prefix="patchelf-cache-source-review-") as tmp:
        root = Path(tmp)
        native = root/"native"
        archive = Path.home()/".cache/patchelf-research/verified-native"/sha/"patchelf.zst"
        subprocess.run(["zstd","-dq",archive,"-o",native],check=True)
        native.chmod(0o700)
        assert digest(native.read_bytes()) == sha
        fixtures(repo,root)
        cached = root/"cached"
        subprocess.run([native,"--build-resolution-cache","--output",cached,root/"watch"],check=True)
        driver = root/"Read.lean"
        template = (HERE/"source-proof/RegisteredCase.lean").read_text()
        assert template.count("let [file,dest]") == template.count("[(25,47),(25,50)]") == 1
        driver.write_text(template.replace("let [file,dest]","let file :: dest :: table :: selected")
                                  .replace("[(25,47),(25,50)]","selected.map (fun r => (table.toNat!,r.toNat!))"))
        notes = root/"Notes.lean"
        notes.write_text("""import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "SOURCE DEST")
  let a ← IO.FS.readBinFile src
  let b ← IO.FS.readBinFile dst
  let va ← IO.ofExcept (view a)
  let vb ← IO.ofExcept (view b)
  let old ← IO.ofExcept (va.runtimeCacheNotes a)
  let now ← IO.ofExcept (vb.runtimeCacheNotes b)
  let kept ← IO.ofExcept (retainedNotes a)
  let fresh ← IO.ofExcept (retainedNotes b)
  IO.println s!"{old.length} {now.length} {kept == fresh}"
""")
        original = cached.read_bytes()
        cases = [
            ("late",original,25),("early",CACHE["permute"](original),25),
            ("crossed",CROSSED["reordered"](original,False),25),
            ("reversed",CROSSED["reordered"](original,True),20),
            ("cacheless",(root/"watch").read_bytes(),25),
            ("erased-owner",HIGH["CTL"]["note_owner"](cached),25),
            ("high-owner",HIGH["high_owner"](cached),25)]
        high = HIGH["high_owner"](cached)
        cases.extend([("subscribed-50-late",high,25),
                      ("subscribed-50-early",CACHE["permute"](high),25)])
        for label, data, table in cases:
            single = label.startswith("subscribed-50")
            ids = ["50"] if single else ["47","50"]
            src, dst = root/"source", root/"output"
            src.write_bytes(data)
            dst.write_bytes(b"untouched")
            loader(src)
            subprocess.run([native,"validate",src],capture_output=True,check=True)
            run = subprocess.run([lean,"--run",driver,src,dst,str(table),*ids],capture_output=True,text=True)
            assert src.read_bytes() == data
            if label in ("late","early","crossed","reversed") or (selective and single):
                assert run.returncode == 0 and not run.stderr, run
                subprocess.run([native,"validate",dst],capture_output=True,check=True)
                assert CROSSED["BOUNDARY"]["first_needed"](dst.read_bytes()) == (b"libboth.so:x",b"libother.so:x")
                if single:
                    assert HIGH["read50"](dst.read_bytes()) == 200
                else:
                    note, _, objects = CACHE["observe"](dst)
                    assert note is None and [o[-1] for o in objects] == [200,200]
                r = subprocess.check_output([lean,"--run",notes,src,dst],text=True).strip()
                assert r == "1 0 true", r
                loader(dst)
                print(label,digest(data),digest(dst.read_bytes()),run.stdout.strip())
            else:
                assert run.returncode != 0 and dst.read_bytes() == b"untouched"
                print(label,digest(data),run.stderr.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean",type=Path)
    parser.add_argument("--selective",action="store_true")
    args = parser.parse_args()
    run(args.lean,args.selective)
