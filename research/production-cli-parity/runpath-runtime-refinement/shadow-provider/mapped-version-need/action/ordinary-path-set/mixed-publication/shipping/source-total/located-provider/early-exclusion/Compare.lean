import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
def main (args : List String) : IO Unit := do
  let dir := args[0]!
  let dest := args[1]!
  for file in ["both-b","busy","allbusy","dynbusy","hold4","single","duplicate","single-equal","occupied-equal","held-equal"] do
    let src ← IO.FS.readBinFile (dir++"/"++file)
    for operand in ["VER_2","a","GIN/a","X$ORIGIN/a"] do
      let val := mixedPathSpelling src "$ORIGIN/a".toUTF8 [("libchoice.so".toUTF8,operand.toUTF8)]
      match val with
      | .ok out =>
        IO.FS.writeBinFile (dest++"/"++file++"-"++toString (hash operand)) out
        IO.println s!"{file} {operand} ok"
      | .error e => IO.println s!"{file} {operand} {e}"
