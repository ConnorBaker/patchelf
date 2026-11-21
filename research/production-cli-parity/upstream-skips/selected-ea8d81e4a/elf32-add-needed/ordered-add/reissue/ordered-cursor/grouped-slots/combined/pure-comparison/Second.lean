import DirectPublication
open Patchelf Elf CLI ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  for arg in args do
    let src ← IO.FS.readBinFile arg
    let some q := dependencyCursor src | throw (IO.userError "cursor missing")
    let name := "libbar.so".toUTF8
    match DirectRemoval.fromSource src name q with
    | .ok w => IO.FS.writeBinFile (arg++".cert") w.val; IO.println s!"{arg} source-ok"
    | .error e => IO.println s!"{arg} {e}"
