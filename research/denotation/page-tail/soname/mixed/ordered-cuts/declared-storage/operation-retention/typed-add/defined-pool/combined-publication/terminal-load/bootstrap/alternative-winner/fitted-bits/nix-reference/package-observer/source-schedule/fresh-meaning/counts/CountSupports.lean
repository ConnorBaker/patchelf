import MappedNameCells
import Patchelf.Elf.SourceInsertion.Relocations
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredMeaning DirectRelocations

def sameMapped (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (a n : Nat) :
    Except String {b : ByteArray // v.runtimeBytes (some layers) src a n = .ok b ∧
      v.runtimeBytes (some layers) (emit src ws) a n = .ok b} := do
  let ⟨s,hs⟩ ← marked (v.runtimeOrigin (some layers) src a n)
  let ⟨safe⟩ ← OrdinaryNames.demand (Licensed src ws [s]) "changed mapped count source"
  return ⟨s.bytes src,mappedBytes hs,by rw [mappedBytes ((StoredMeaning.origin_same v src ws ..).trans hs),emit_read safe (by simp)]⟩

def selectedWindows (rows : Rows) : List (Nat × Nat) :=
  roles.filterMap fun p => do
    let a ← (coord rows p.1).toOption.join
    let n ← (required rows p.2).toOption
    guard (n != 0)
    return (a,n)

theorem selected_mem (h : Selected rows a n) : (a,n) ∈ selectedWindows rows := by
  obtain ⟨p,hp,ha,hn,nonzero⟩ := h
  exact List.mem_filterMap.mpr ⟨p,hp,by simp [ha,hn,nonzero,guard,Except.toOption]⟩

def coverWindows (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) :
    (xs : List (Nat × Nat)) → Except String (PLift (∀ x ∈ xs,
      v.runtimeBytes (some layers) src x.1 x.2 = v.runtimeBytes (some layers) (emit src ws) x.1 x.2))
  | [] => pure ⟨by simp⟩
  | (a,n)::xs => do
    let ⟨_,h⟩ ← sameMapped v src ws layers a n
    let ⟨rest⟩ ← coverWindows v src ws layers xs
    return ⟨by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|member
      · exact h.1.trans h.2.symm
      · exact rest x member⟩

end Patchelf.Elf.ClassView.RuntimePathStop
