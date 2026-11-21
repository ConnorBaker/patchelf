import Patchelf.CLI.Flags

def main (args : List String) : IO Unit := do
  for file in args do
    let source ← IO.FS.readBinFile file
    let v ← IO.ofExcept (Patchelf.Elf.ClassView.view source)
    for code in [0, 3] do
      let staged ← IO.ofExcept (Patchelf.CLI.setClassOsAbi v source code)
      for tag in [15, 29] do
        let text := "$ORIGIN/libs".toUTF8
        let direct := (PoolAppend.Direct.construct staged text tag 4096).map Subtype.val
        let retried := Patchelf.CLI.directWithRoom staged text tag 4096
        for (label, result) in [("original", direct), ("preferred", retried)] do
          let name := file ++ "." ++ toString code ++ "." ++ toString tag ++ "." ++ label
          match result with
          | .ok out => IO.FS.writeBinFile (name ++ ".out") out
          | .error msg => IO.FS.writeFile (name ++ ".error") msg
