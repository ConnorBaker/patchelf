import ElectedCommands
open Patchelf.Research.NativeSetFile.Elected
def main (args : List String) : IO Unit := do
  let text :: files := args | throw (IO.userError "expected TEXT and at least one ELF path")
  if files.isEmpty then throw (IO.userError "missing ELF path")
  for file in files do
    let src ← IO.FS.readBinFile file
    match qualify src text.toUTF8 with
    | .error why => IO.println s!"{file}: refused: {why}"
    | .ok accepted =>
      IO.println s!"{file}: qualified: {accepted.index}, dyn={accepted.reading.head.dyn.link}, sym={accepted.reading.sym.link}"
#print axioms Patchelf.Research.NativeSetFile.Elected.Ready.commands
