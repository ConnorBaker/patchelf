import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    let v ← IO.ofExcept (view b)
    let q ← IO.ofExcept (InitialLoadTail.acquire v b)
    IO.println s!"{f} {q.map fun (_,xs) => xs.map fun (x : Span × ObjectPayload) => (x.1.len,x.2.2.size)}"
