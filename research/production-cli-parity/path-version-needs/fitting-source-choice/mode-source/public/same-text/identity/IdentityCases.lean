import TruePublic
open OriginalComparison.ForceCLI
def main (files : List String) : IO Unit := do
  let req :: files := files | throw (IO.userError "request text file and ELF inputs required")
  let t ← IO.FS.readFile req
  for f in files do
    let src ← IO.FS.readBinFile f
    let showResult := fun {α : Type} (r : Except String α) => match r with
      | .ok _ => "admitted"
      | .error reason => reason
    IO.println (repr (f, showResult (nominal src t.toUTF8), showResult (identityCommand src t "result.so" f)))
