import Reading
import ObjectCertify
open Patchelf.Elf ClassView Encoder
namespace FixedOrigin.Normal

structure Observed (src text dst : ByteArray) (before : PathNameSource) extends Reading src text dst before where
  objects : Objects.Retained src dst before role

def Core.objectsFor (p : Core src text)
    (raw : Reading src text p.raw p.start.s) (last : Reading src text p.out p.start.s) :
    Except String (Observed src text p.raw p.start.s × Observed src text p.out p.start.s) := do
  let a ← Objects.rawNominal p.a.table.placed raw.role
  let ra ← Objects.retained src (Version.encoded p.a.table.placed) p.start.s raw.role a
  let b ← Objects.filledNominal src p.a.table.placed _ _ last.role p.originalRoom p.plannedRoom
  let rb ← Objects.retained src (Version.filled src p.a.table.placed _ _ p.originalRoom p.plannedRoom) p.start.s last.role b
  return (⟨raw,ra⟩,⟨last,rb⟩)
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.Core.objectsFor
