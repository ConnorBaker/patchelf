import IntervalAssignments
import SpellingBatch
import ElfTheory.PathFitting

open Editor Editor.Header ElfTheory IntervalAssignments

namespace PrefixSource

theorem bounded {pool : Area} (license : feasible src ws held) (member : (pos,payload) ∈ ws)
    (wire : Indirect.spelling payload j = some name) (origin : pos+j = pool.pos+i)
    (inside : i+name.size < pool.len) :
    Indirect.spelling (pool.bytes (emit src ws)) i = some name := by
  have installed := (realizes license).2.1 _ member
  change (emit src ws).extract pos (pos+payload.size) = payload at installed
  rw [← installed] at wire
  exact Indirect.spelling_extract_iff.mpr
    ⟨origin ▸ (Indirect.spelling_extract_iff.mp wire).1,inside⟩

/-- The ordinary fixed-slot path packet supplies the same interval license. -/
example (s : PathFitting.Slot src name) :
    Indirect.spelling (s.pool.bytes (emit src s.writes)) s.index = some name := by
  have old := Indirect.spelling_extract_iff.mp s.oldName
  have room := (StringPool.lookup_wire old.1).1
  let b := StringPool.fillPath s.old name s.free
  have supported : feasible src s.writes [] := by
    simp [feasible,PathFitting.Slot.writes,Area.stop,PathFitting.Slot.pos,room,preserves]
  have localWire : Indirect.spelling b 0 = some name := by
    have h := StringPool.fillPath_reads .empty s.old name .empty s.free s.fits s.clean
    simpa [b,Indirect.spelling,Except.toOption] using congrArg Except.toOption h
  refine bounded supported (by exact List.Mem.head _) localWire (by rfl) ?_
  rcases s.fits with h | h <;> omega

end PrefixSource
