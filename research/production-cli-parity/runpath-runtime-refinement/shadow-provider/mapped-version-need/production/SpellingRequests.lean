import PathStrings
import SpellingNames
open Patchelf.Research.VerdefPath
namespace Patchelf.Elf.NeededReplacement
open StoredNeeded ClassView
/-- The same finite source licence suffices for the requested lookup in every
    selected pool whose indexed spelling contributed its write. -/
theorem spellBytes_requested {src text : ByteArray} {writes : Words} {reads : List Span}
    (h : Licensed src writes reads) (pool : Span) (off : Nat)
    (inside : pool.pos+pool.len ≤ src.size) (room : off+text.size < pool.len)
    (safe : StringTable.NoNullBytes text)
    (wanted : (⟨pool.pos+off,text.size+1⟩,text.push 0) ∈ writes) :
    (StringTable.mk (pool.bytes (emit src writes))).lookup off = some text := by
  let touched : Span := ⟨pool.pos+off,text.size+1⟩
  have bytes : touched.bytes (emit src writes) = text.push 0 := emit_word h wanted
  have fits : touched.pos+touched.len ≤ (emit src writes).size := by
    simp only [touched,emit_size]; omega
  apply changed_lookup pool off (by simpa using inside) room safe
  · intro j hj
    have eq := congrArg (fun b : ByteArray => b[j]?) bytes
    change (touched.bytes (emit src writes))[j]? = (text.push 0)[j]? at eq
    rw [pool_byte touched fits _ (by dsimp [touched]; omega)] at eq
    have sameByte : (text.push 0)[j]? = text[j]? := by
      change (text.data.push 0)[j]? = text.data[j]?
      exact (Array.getElem?_push_lt hj).trans (getElem?_pos text.data j hj).symm
    simpa only [touched,sameByte] using eq
  · have eq := congrArg (fun b : ByteArray => b[text.size]?) bytes
    change (touched.bytes (emit src writes))[text.size]? = (text.push 0)[text.size]? at eq
    rw [pool_byte touched fits _ (by dsimp [touched]; omega)] at eq
    have end_ : (text.push 0)[text.size]? = some 0 := by
      change (text.data.push 0)[text.data.size]? = some 0
      exact Array.getElem?_push_size
    simpa only [touched,end_] using eq
end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.spellBytes_requested
