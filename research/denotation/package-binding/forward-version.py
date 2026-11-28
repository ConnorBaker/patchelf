"""Compare the existing requester word read and the frozen interval trial on the same PLT calls."""
import os
from pathlib import Path
import struct
import subprocess as sp
import sys
import tarfile
import tempfile

from compare import ELECTION, MODEL, READER

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUNTIME = """
import ElfInput
import ForwardInput
import ElfTheory.LoadMapping
open Editor Header
private def profiles (sizes : List (Nat × Nat)) :=
  let ps := (sizes.map fun (f,m) => Entry.mk 0 1 ⟨0,f⟩ 0 m 4 4096 0).toArray
  let affine := [false,true].all fun role => ((Runs.versionRuns ps role 4096 12 2 4096).map Prod.snd) == [.inl 12]
  let physical := (ElfTheory.LoadMapping.originalAreas? 4096 ps [4096] [⟨12,2⟩]).map fun as => as.map (·.pos)
  let nominal := match PackageBinding.ElfInput.region ps 12 2 with
    | .ok a => toString a.pos
    | .error e => e
  (affine, physical, nominal)
#guard profiles [(16,16)] == (true,some [12], "12")
#guard profiles [(8,10)] == (true,none, "missing or ambiguous runtime LOAD")
#guard profiles [(16,16),(16,16)] == (true,some [12], "missing or ambiguous runtime LOAD")
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let words := fun p => (p : Except String PackageBinding.Package).map fun q => q.imports.map (·.version)
    let want := ["VERS_2".toUTF8, "VERS_1".toUTF8]
    unless (words (PackageBinding.ForwardInput.readSlots b [0x20000,0x20008])).toOption == some want do
      throw (IO.userError file)
    match words (PackageBinding.ElfInput.readSlots b [0x20000,0x20008]) with
    | .ok xs => unless file == "baseline.so" && xs == want do throw (IO.userError file)
    | .error why => unless file != "baseline.so" && why == "missing or ambiguous runtime LOAD" do throw (IO.userError why)
"""


def check(w):
    with tarfile.open(ROOT/"research/production-cli-parity/runtime-path-stop/version-symbol-association/recorded-files.tar.gz") as archive:
        for name in ["source.so", "old/libhiapi.so", "new/libhiapi.so"]:
            (w/name).parent.mkdir(exist_ok=True)
            (w/name).write_bytes(archive.extractfile(name).read())
    raw = bytearray((w/"source.so").read_bytes())
    (w/"baseline.so").write_bytes(raw)
    assert struct.unpack_from("<5H", raw, 766) == (0,2,3,1,1)
    ph, = struct.unpack_from("<Q", raw, 32)
    spare = ph + 4*56
    assert struct.unpack_from("<I", raw, spare)[0] == 0x6474e550
    # Keep LOADs in increasing address order and preserve the first RX page's origin/flags.
    raw[spare:spare+56] = raw[ph+56:ph+112]
    struct.pack_into("<II6Q", raw, ph+56, 1,5,766,766,766,10,10,65536)
    (w/"alias.so").write_bytes(raw)
    files = ["baseline.so", "alias.so"]
    for directory, exe in [("theory","patchelf-theory"), ("editor","patchelf")]:
        tool = ROOT/directory/".lake/build/bin"/exe
        for original in ["baseline.so","alias.so"]:
            dest = f"{directory}-{original}"
            assert sp.check_output([tool,"--print-rpath","--set-rpath","$ORIGIN/new","--output",dest,original],cwd=w) == b"$ORIGIN/old\n"
            assert sp.check_output([tool,"--print-rpath",dest],cwd=w) == b"$ORIGIN/new\n"
            if original == "alias.so":
                files.append(dest)
            for name in [original,dest]:
                for mode in [os.RTLD_LAZY,os.RTLD_NOW]:
                    guest = 'import ctypes as c,sys; h=c.CDLL(sys.argv[1],mode=int(sys.argv[2])); print(h.answer(),h.second_need())'
                    env = {k:v for k,v in os.environ.items() if not k.startswith("LD_")}
                    assert sp.check_output([sys.executable,"-c",guest,str(w/name),str(mode)],env=env) == b"35 99\n"

    # Reuse the exact interval and fault-aware word semantics; omit the unrelated editor constructor.
    patch = (HERE/"version-retag-slices.patch").read_text()
    def chunk(start, stop):
        lines = patch[patch.index("+"+start):patch.index("+"+stop)].splitlines()
        return "\n".join(line[1:] for line in lines if line.startswith("+"))
    code = chunk("private abbrev VersionLabel", "private def Image.versionExtents") + "\n" + chunk("private abbrev VersionValue", "private abbrev VersionGoal")
    env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,[w,ROOT/"theory/.lake/build/lib/lean",ROOT/"editor/.lake/build/lib/lean",ROOT/"editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    def build(name, source):
        (w/(name+".lean")).write_text(source)
        sp.run(["lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],cwd=w,env=env,check=True)
    for src in [ELECTION,MODEL,READER]:
        build(src.stem,src.read_text())
    build("Runs","import Editor.Dynamic\nopen Editor Header\nnamespace Runs\n"+code.replace("private ","")+"\nend Runs\n")
    old = '  f.read b (← region ps (base+2*ordinal) 2).pos 2'
    new = '''  let rs := Runs.versionRuns ps false 4096 (base+2*ordinal) 2 b.size
  (Runs.versionWord? f (Runs.versionBytes b ((0,.inl 0),rs)).2 0).elim (.error "unreadable version word") .ok'''
    src = READER.read_text()
    assert src.count(old) == 1
    build("ForwardInput","import Runs\n"+src.replace("PackageBinding.ElfInput","PackageBinding.ForwardInput").replace(old,new))
    (w/"Read.lean").write_text(RUNTIME)
    sp.run(["lean","-DwarningAsError=true","--run","Read.lean",*files],cwd=w,env=env,check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="elf-forward-version-") as tmp:
        check(Path(tmp))
