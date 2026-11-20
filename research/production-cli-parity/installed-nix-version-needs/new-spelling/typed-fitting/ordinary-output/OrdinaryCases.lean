import FittingOrdinary
open Patchelf.Elf Patchelf.CLI Patchelf.Research.FittingOuter
def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "expected input and request")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let opts : Options := {outputPath := some ⟨"destination"⟩}
  let ⟨_,a,_⟩ ← IO.ofExcept (qualified src text opts "destination" #[file])
  IO.println s!"source-qualified ordinaryPathOutput: slot [{a.start},{a.stop}], {a.words.length} physical assignment(s)"
