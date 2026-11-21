import CertifiedFile

open Patchelf Patchelf.Elf Patchelf.CLI PackageRpath.Ordinary CanonicalFitting

private def status (r : Except String α) : String :=
  match r with | .ok _ => "accepted" | .error e => e

def main (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    let text := "$ORIGIN/../lib".toUTF8
    let fitted := do
      let pe ← (parse src).mapError reprStr
      let ⟨s,_⟩ ← select opts src text pe.elf
      OrdinaryValidity.selected s src text |>.map fun _ => ()
    IO.println (String.intercalate "\t" [path,status ((validateBytes src).mapError reprStr),status fitted])
