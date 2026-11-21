import LinkedVersions
import ModeResidual
open Patchelf Elf ClassView StoredNeeded ModeVersions
def probe (src text : ByteArray) (tag : Nat) : Except String (List Nat × Nat × Nat) := do
  let s ← ModeWitness.acquire src text tag
  let c ← ModeVirtual.capture s
  let z ← linked s c
  let t ← residual s
  let out := emit src s.ws
  let fresh ← view out
  unless (← PathVersionNeeds.sections out fresh) == z.val do throw "linked result differs"
  unless (← namedResidual fresh out) == t.val do throw "residual differs"
  return (z.val.map List.length,t.val.1.size,t.val.2.size)
def runCases (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    for tag in [15,29] do
      IO.println s!"{System.FilePath.fileName name} {tag} {repr (probe src "/nonexistent".toUTF8 tag)}"
#eval show IO Unit from do
  let paths := ((← IO.getEnv "MODE_VERSION_FILES").getD "").splitOn " "
  runCases (paths.filter (· != ""))
