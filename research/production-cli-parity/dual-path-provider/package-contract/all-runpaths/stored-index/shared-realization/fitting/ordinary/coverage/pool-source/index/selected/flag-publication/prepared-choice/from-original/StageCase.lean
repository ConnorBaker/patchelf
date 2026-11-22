import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  let [source, dest] := args | throw (IO.userError "SOURCE DEST")
  let raw := "$ORIGIN/../lib".toUTF8
  let .files a ← parseFlagArgs ["--force-rpath","--set-rpath","$ORIGIN/../lib","--output",dest,source] {}
    | throw (IO.userError "flags")
  let opts : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let input ← IO.FS.readBinFile source
  let showResult (name : String) (e : Except IO.Error ByteArray) : IO Unit := do
    match e with
    | .error why => IO.println s!"{name} refused {why}"
    | .ok out =>
      IO.FS.writeBinFile (dest++"."++name) out
      let approved := (preparePathOrNeeded a opts ⟨source⟩ input out).map (fun _ => true)
      IO.println s!"{name} {out.size} bytes, publication {repr approved}"
  showResult "preferred" (← (preferredPathOutput a opts input).toBaseIO)
  showResult "typed" (← (ordinaryPathOutput a opts input).toBaseIO)
  let placement := do
    let write := fun (page : Option Nat) => setClassPath input raw true none (page.getD 4096) false
    (← PathOccurrences.evidence input raw true).place input raw true none write
  match placement with
  | .error why => IO.println s!"class refused {why}"
  | .ok out => IO.FS.writeBinFile (dest++".class") out; IO.println s!"class returned {out.size} bytes"
