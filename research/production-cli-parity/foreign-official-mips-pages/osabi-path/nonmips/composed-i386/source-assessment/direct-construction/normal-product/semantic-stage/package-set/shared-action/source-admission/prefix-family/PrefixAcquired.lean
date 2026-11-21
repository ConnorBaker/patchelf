import PrefixInterval
open Patchelf Elf ClassView PoolAppend
namespace PrefixFamily
set_option smartUnfolding false
private theorem picked (r : Except String α) {x : α} (h : r=.ok x) :
    read r=.ok ⟨x,h⟩ := by cases h; rfl

/-- A nonempty request does not require another assumption about source selection. -/
theorem reelect (o : Source src old) (text : ByteArray) :
    original src text=.ok (atText o text) := by
  delta original
  rw [picked _ o.viewRead]
  dsimp only [bind,Except.bind]
  rw [picked _ o.named]
  dsimp only [bind,Except.bind]
  rw [picked _ o.strings]
  dsimp only [bind,Except.bind]
  rw [picked _ o.index]
  dsimp only [bind,Except.bind]
  conv => lhs; arg 2; rw [o.owner]
  exact dif_pos o.owner

/-- The source picker and allocator reached by the normal preparation bind, at the
    same chosen original owner and request. The dependent result includes its shift. -/
theorem selectedPrefix (o : Source src old) (h : Interval o limit) (text : ByteArray) (bound : text.size≤limit) :
    (do let original ← original src text
        let p ← original.prefix 4096
        pure p.d : Except String Nat) = .ok 4096 := by
  obtain ⟨p,hp,size⟩ := prefix_at o h text bound
  simp [reelect o text,hp,size,pure,Except.pure,bind,Except.bind]
end PrefixFamily
#print axioms PrefixFamily.selectedPrefix
