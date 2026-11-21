import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def main (args : List String) : IO Unit := do
  for tab in args do
    for line in (← IO.FS.readFile tab).trimAscii.toString.splitOn "\n" do
      let xs := line.splitOn "\t"
      let i := xs.idxOf "--replace-needed"
      let p := [(xs[i+1]!.toUTF8,xs[i+2]!.toUTF8)]
      let a ← IO.FS.readBinFile xs.getLast!
      let b ← IO.FS.readBinFile xs[xs.length-2]!
      if b == "SENTINEL".toUTF8 then
        IO.println s!"{tab} {xs.head!} refusal"
        continue
      let get := fun v => do providerRows v (← view v)
      let old ← IO.ofExcept (get a)
      let fresh ← IO.ofExcept (get b)
      let wanted := old.map (Array.map fun (k,n) => (k,if k==1 then n.map (rename p) else n))
      IO.println s!"{tab} {xs.head!} {fresh == wanted} {a == b}"
