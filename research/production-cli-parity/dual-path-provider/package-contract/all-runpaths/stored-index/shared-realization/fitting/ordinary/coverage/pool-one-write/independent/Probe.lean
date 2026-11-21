import Single
open Patchelf Elf ClassView MappedPathSet

def describe {α : Type} (x : Except String α) : String := match x with
  | .ok _ => "ok"
  | .error e => e

def main (args : List String) : IO Unit := do
  let [f,outputBase] := args | throw <| IO.userError "input, output outputBase"
  let src ← IO.FS.readBinFile f
  let before ← IO.ofExcept (pathNameSource src)
  let some before := before | throw <| IO.userError "no input roles"
  for (mode,raw) in [("literal","$ORIGIN/../lib".toUTF8),("counted","$ORIGIN/../lib".toUTF8 ++ ⟨#[0,116,97,103]⟩)] do
    for (writer,act) in [("old",moveRawPool),("one",Single.moveRawPool)] do
      let visible := raw.extract 0 (raw.data.findIdx (· == 0))
      let result := act src before raw true
      match result with
      | .error e => IO.println s!"{mode}\t{writer}\t{e}"
      | .ok out =>
        IO.FS.writeBinFile (outputBase++"."++mode++"."++writer++".raw") out
        let direct := check src before visible true out (raw.data.contains 0)
        let counted := checkRaw src before raw true out
        let cleaned := do
          let clean ← cleanup src before out (moved := true)
          check src before visible true clean
        if let .ok bytes := cleaned then IO.FS.writeBinFile (outputBase++"."++mode++"."++writer++".clean") bytes
        IO.println s!"{mode}\t{writer}\tok\t{describe direct}\t{describe counted}\t{describe cleaned}"
