import Values
open Patchelf Patchelf.Elf ClassView Patchelf.CLI PreparedReview

def main (argv : List String) : IO Unit := do
  let [file, destination, name] := argv | throw <| IO.userError "source native-output operand"
  let input ← IO.FS.readBinFile file
  let actual ← IO.FS.readBinFile destination
  let text := name.toUTF8
  let a : FlagArgs := {values := [("--output",.inl destination),("--set-rpath",.inr text)],files := #[file]}
  let opts : Options := {outputPath := some destination}
  let (stage,candidate) ← try
    pure ("preferred", ← preferredPathOutput a opts input)
  catch e =>
    IO.println s!"preferred refused: {e}"
    pure ("class", ← IO.ofExcept (setClassPath input text false none 4096 false))
  let (bytes,subject) ← IO.ofExcept (pathOrNeededBytes a opts input candidate)
  IO.println s!"{stage} proposed={candidate.size} emitted={bytes.size} changed={candidate != bytes} warning-proposed={repr (keptUnnamedSymbol? input subject)} warning-emitted={repr (keptUnnamedSymbol? input bytes)}"
  unless bytes == actual && subject == candidate do throw (IO.userError "native output or warning subject disagrees")
