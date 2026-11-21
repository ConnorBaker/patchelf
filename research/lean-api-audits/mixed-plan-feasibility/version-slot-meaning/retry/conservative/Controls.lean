import Retry
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def main (args : List String) : IO Unit := do
  let work := args.head!
  for key in args.tail! do
    let src ← IO.FS.readBinFile (work++"/"++key)
    let pairs := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
    let text := if key=="empty-path" then ByteArray.empty else "$ORIGIN/a".toUTF8
    for (writer,res) in [("old",Historical.mixedPathSpelling src text pairs),
                          ("candidate",mixedPathSpelling src text pairs)] do
      match res with
      | .ok bytes =>
        IO.FS.writeBinFile (work++"/"++key++"-"++writer) bytes
        IO.println s!"{key} {writer} ok"
      | .error msg => IO.println s!"{key} {writer} error: {msg}"
