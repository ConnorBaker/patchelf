import ValidPairLaw
open Patchelf Elf CLI
def short (x : Except String α) := x.map (fun _ => ())
def main (args : List String) : IO Unit := do
  let [file,ordinary,invalid] := args | throw (IO.userError "SOURCE OUT INVALID")
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile ordinary
  let bad ← IO.FS.readBinFile invalid
  let a : FlagArgs := {flags:=["--force-rpath"],values:=[("--output",.inl ""),("--set-rpath",.inr "$ORIGIN/../lib".toUTF8)]}
  let opts : Options := {forceRpath:=true}
  IO.println s!"scope {pathRequiresValid a opts src}; original validation {repr ((validateBytes src).mapError (·.message))}"
  for (label,x) in [("issued",out),("supplied-overlap",bad)] do
    let old := pathCandidate a opts src x
    let new := pathOrNeededBytes a opts src x
    IO.println s!"{label}: old {repr (short old)}, emitted=input {(old.toOption.map Prod.fst) == some x}, declared {repr ((validateBytes x).mapError (·.message))}, ready {repr (short new)}"
  for (label,p) in [("valid emitted/invalid warning",(out,some bad)),("invalid emitted/valid warning",(bad,some out))] do
    IO.println s!"{label}: {repr (short (preparedPath true (.ok p)))}"
  IO.println s!"previous error {repr (short (preparedPath true (.error "earlier rejection")))}"
