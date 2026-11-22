import Election
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded CLI MappedPathSet
namespace IndexedNames

structure FittedNames (src raw : ByteArray) (extra : List Span) (tag : Nat) where
  source : PathNameSource
  slot : VersionSlot src
  words : Words
  acquired : fittedSlot src raw extra = .ok (source,slot)
  result : slot.convert tag = .ok (emit src words)
  names : Election src words raw tag

def fit (src raw : ByteArray) (extra : List Span) (tag : Nat) : E (FittedNames src raw extra tag) := do
  let ⟨(s,slot),read⟩ ← marked (fittedSlot src raw extra)
  let ⟨(ws,rs),plan⟩ ← marked (slot.plan tag)
  let ⟨rights⟩ ← needP (Licensed src ws rs) "incompatible slot writes"
  return ⟨s,slot,ws,read,by simp [VersionSlot.convert,plan,DynamicRows.write_useful rights,bind,Except.bind],
     ← elected src ws raw tag⟩

end IndexedNames
#print axioms IndexedNames.fit
