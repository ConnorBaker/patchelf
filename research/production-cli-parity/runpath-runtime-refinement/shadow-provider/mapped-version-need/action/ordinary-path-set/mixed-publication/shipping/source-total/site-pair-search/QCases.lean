import Q
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    match MixedStorage.qualify src "$ORIGIN/a".toUTF8 [("libchoice.so".toUTF8,"VER_2".toUTF8)] with
    | .ok o => IO.println s!"{file}: source admitted {o.val.length} assignments"
    | .error e => IO.println s!"{file}: {e}"
