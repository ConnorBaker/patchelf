import QualifyFrom
open Patchelf Patchelf.Elf Patchelf.CLI

def compareFiles (args : List String) : IO Unit := do
  let [file,request,mode,expected] := args | throw (IO.userError "source request mode d18-output")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let force := mode == "rpath"
  IO.println (reprStr (qualify src text force))
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let .bytes out ← IO.ofExcept ((replacePathRowsBytes {forceRpath := force} src e text).mapError CliError.message)
    | throw (IO.userError "expected output bytes")
  let gold ← IO.FS.readBinFile expected
  IO.println s!"size={out.size} same={out == gold}"
  unless out == gold do throw (IO.userError "output differs")
def main := compareFiles
