"""Bind the namespace-disambiguated executable snapshot to exact product source."""
import argparse
import hashlib
from pathlib import Path
import subprocess

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("checkout",type=Path)
args=ap.parse_args()
here=Path(__file__).resolve().parent
def blob(path):
    return subprocess.check_output(["git","-C",args.checkout,"show","87ac76c:"+path]).decode()
old=blob("lean/Patchelf/Elf/VersionDefinitions.lean")
assert hashlib.sha256(old.encode()).hexdigest()=="60eb8254f4c0354c1bad579904d0859d8530c9b0472f57988355fb93c268d325"
part=old[old.index("def definitionNames "):old.index("/-- A writer can")]
part=part.replace("def View.versionDefinitions","def originalSelected").replace("def definitionNames","def originalNames").replace("← definitionNames ","← originalNames ").replace("def readVersionDefinitions","def originalRead").replace("v.versionDefinitions input","originalSelected v input")
assert (here/"Snapshot.lean").read_text()=="import Patchelf.Elf.VersionDefinitions\nnamespace VerdefAdequacy\nopen Patchelf.Elf ClassView\n"+part+"\nend VerdefAdequacy\n"
cli=blob("lean/Patchelf/CLI.lean")
actual=cli[cli.index("def withVersionPath"):cli.index("\ndef replacePathRowsBytes")]
expected=actual.replace("def withVersionPath","def originalDispatch").replace("Elf.ClassView.SourceDefinitions","SourceDefinitions").replace("Elf.Layout.ShType","Layout.ShType").replace("Elf.ClassView.readVersionDefinitions","originalRead").replace("realize (some ⟨source,h⟩)","realize (some (fromOriginal ⟨source,h⟩))")
source=(here/"Caller.lean").read_text()
assert expected.strip()==source[source.index("def originalDispatch"):source.index("\ntheorem dispatch_agree")].strip()
