import Registered

open OriginalField

def main (args : List String) : IO Unit := do
  let request :: files := args | throw (IO.userError "expected a path spelling and ELF files")
  let stream ← IO.getStdout
  for file in files do
    let original ← IO.FS.readBinFile file
    match fromOriginal original request.toUTF8 with
    | .error why => stream.putStrLn s!"refused\t{why}"
    | .ok result =>
      let spans := Patchelf.Elf.ClassView.MappedPathSet.relativeReads result.area result.reads
      stream.putStrLn s!"qualified\t{result.cut}\t{spans.eraseDups.length}"
    stream.flush
