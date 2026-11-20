import Apps
import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.Apps
def probe (bs : ByteArray) : Except String (List (Nat × Except String ByteArray)) := do
  let v ← view bs
  let worlds ← phtWorlds v (fun i => v.format.field bs v.format.program (v.phBase i)) .both
  return worlds.map fun (page,layers,_) => (page,v.runtimeBytes (some layers) bs 0x30008 4)
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept <| (parse src).mapError (fun _ => "ELF parse")
    let (dst,_,frame) ← IO.ofExcept (ResolutionCache.prepareEdit src pe.elf)
    IO.println s!"{file} identity={dst == src} frame={frame.isSome}"
    for (name,bs) in [("input",src),("prepared",dst)] do
      IO.println s!"{name} runtimeBytes={repr (probe bs)}"
      IO.println s!"{name} Apps.observe={repr (observe bs [⟨0x30008,4⟩])}"
