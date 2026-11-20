import CommandSource
open Patchelf.Elf ClassView Patchelf.Research.RawNeededCommand

def main (args : List String) : IO Unit := do
  let [input,dir] := args | throw <| IO.userError "input output-directory"
  let src ← IO.FS.readBinFile input
  let cases := [("ff",ByteArray.mk #[108,105,98,255,46,115,111]),
    ("utf8",ByteArray.mk #[108,105,98,239,191,189,46,115,111]),
    ("empty",ByteArray.empty),("nul",ByteArray.mk #[108,105,98,255,46,115,111,0,65])]
  for (label,text) in cases do
    IO.FS.writeBinFile (System.FilePath.mk dir / s!"{label}.operand") text
    for adding in [true,false] do
      let result := if adding then addDynamicNeededBytes src [text] 4096 false
        else removeDynamicStringsBytes src [text] false
      let mode := if adding then "add" else "remove"
      match result with
      | .error e =>
        IO.FS.writeFile (System.FilePath.mk dir / s!"{mode}-{label}.error") e
        IO.println s!"CORE REFUSED {mode}/{label}: {e}"
      | .ok out =>
        IO.FS.writeBinFile (System.FilePath.mk dir / s!"{mode}-{label}.expected") out
        if label != "nul" || !adding then
          let before ← IO.ofExcept ((← IO.ofExcept (view src)).stringRoles src)
          let after ← IO.ofExcept ((← IO.ofExcept (view out)).stringRoles out)
          let action := if adding then addedDynamicStrings [text] else keptDynamicStrings [text] false
        -- Counted-NUL addition has runtime-visible prefix semantics in allocation fallback.
          unless after == before.map action do throw <| IO.userError s!"role effect differs: {mode}/{label}"
        IO.println s!"CORE {mode}/{label} {src.size} -> {out.size}"
