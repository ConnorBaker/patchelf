import MixedCommand
open OriginalComparison.ForceCLI
def main (args : List String) : IO Unit := do
  let dest :: files := args | throw (IO.userError "directory and source files")
  for file in files do
    let src ← IO.FS.readBinFile file
    let target := (System.FilePath.mk dest)/((System.FilePath.mk file).fileName.getD "image")
    match mixedCommand src "$ORIGIN/providers" target.toString file with
    | .ok ⟨out,_⟩ => IO.FS.writeBinFile target out; IO.println s!"{file} accepted size={out.size} identical={src==out}"
    | .error reason => IO.println s!"{file} refused {reason}"
