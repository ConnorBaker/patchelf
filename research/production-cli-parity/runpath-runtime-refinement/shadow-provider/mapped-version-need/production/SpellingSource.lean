import Patchelf.Elf.NeededSpelling
open Lean Patchelf.Elf ClassView NeededReplacement StoredNeeded
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    match spellingMaterials src "libchoice.so".toUTF8 "VER_2".toUTF8 with
    | .error e => IO.println s!"{path}: source refusal {e}"
    | .ok (_,writes,reads) =>
      let allowed := decide (Licensed src writes reads)
      IO.println s!"{path}: licensed {allowed}; demands {(writes.map fun (s,_) => (s.pos,s.len)).eraseDups}; unique string reads {reads.eraseDups.length}"
