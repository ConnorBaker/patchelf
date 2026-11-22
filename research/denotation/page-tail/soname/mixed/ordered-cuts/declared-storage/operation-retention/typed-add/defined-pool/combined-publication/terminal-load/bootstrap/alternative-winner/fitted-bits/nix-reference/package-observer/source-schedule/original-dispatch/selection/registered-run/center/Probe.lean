import WindowPolicy
open Patchelf Elf ClassView CLI SourceWindow
def main (argv : List String) : IO Unit := do
  let [file,text,key,va,mask] := argv | throw (IO.userError "five arguments")
  let b ← IO.FS.readBinFile file
  let i := va.toNat!
  let bits := mask.toNat!.toUInt8
  let a : FlagArgs := {values := [("--set-rpath",.inr text.toUTF8),("--output",.inl "destination")],files := #[file]}
  let opts : Options := {outputPath := some "destination",consumers := observers i bits key.toUTF8}
  let reading := (SourceWindow.reading i bits b).map fun (l,x,r) => (l.size,x,r.size)
  let check := checkFileContext opts b b
  let keep : StoredAlternative := fun _ _ _ _ => some none
  let templ := (admittedStored? a opts b keep).isSome
  let offer := windowChoice i bits key.toUTF8 b text.toUTF8 b [⟨0,b.size⟩]
  IO.println (reprStr (reading,check,templ,offer.isSome))
