import Patchelf.Elf.MappedPathSet

namespace Patchelf.Research.Apps
open Elf Elf.ClassView
abbrev Request := List Span
abbrev Origins := List (Nat × List Span)
abbrev Reading := List (Nat × List ByteArray)

/-- The request is made in the ELF virtual address space. File positions are local to each input. -/
def origins (src : ByteArray) (qs : Request) : Except String Origins := do
  let v ← view src
  let worlds ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  need (qs.isEmpty || !worlds.isEmpty) "no admitted page world for application read"
  worlds.mapM fun (page,layers,_) => do
    let spans ← qs.mapM fun q => do
      need (q.len != 0) "expected nonempty application read"
      v.runtimeOrigin (some layers) src q.pos q.len
    return (page,spans)

def sampled (src : ByteArray) (o : Origins) : Reading :=
  o.map fun (page,spans) => (page,spans.map (·.bytes src))

def observe (src : ByteArray) (qs : Request) : Except String Reading :=
  (sampled src) <$> origins src qs
end Patchelf.Research.Apps
