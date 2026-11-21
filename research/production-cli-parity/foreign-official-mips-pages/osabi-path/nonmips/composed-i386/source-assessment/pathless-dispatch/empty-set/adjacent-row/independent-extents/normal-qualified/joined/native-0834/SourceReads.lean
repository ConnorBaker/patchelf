import Patchelf.CLI.Flags
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    let txt := "$ORIGIN/libs".toUTF8
    let imports := match Patchelf.CLI.i386Imports b with
      | .ok _ => "ok"
      | .error e => e
    let direct := match Patchelf.CLI.directWithRoom b txt 29 4096 with
      | .ok _ => "ok"
      | .error e => e
    IO.println (f ++ "\t" ++ imports ++ "\t" ++ direct)
