import MappedNameCells
import Relocations
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname DirectRelocations

def sameMapped (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (a n : Nat) :
    Except String {b : ByteArray // v.runtimeBytes (some layers) src a n = .ok b ∧
      v.runtimeBytes (some layers) (emit src ws) a n = .ok b} := do
  let ⟨s,hs⟩ ← marked (v.runtimeOrigin (some layers) src a n)
  let ⟨safe⟩ ← demand (Licensed src ws [s]) "changed mapped count source"
  return ⟨s.bytes src,mappedBytes hs,by rw [mappedBytes ((sameOrigin v src ws ..).trans hs),emit_read safe (by simp)]⟩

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

def emptyGNU (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (a : Nat) :
    Except String (PLift (∀ limit,
      MappedVersym.gnuLookup v.format (v.runtimeBytes (some layers) (emit src ws)) a limit v.format.word =
      MappedVersym.gnuLookup v.format (v.runtimeBytes (some layers) src) a limit v.format.word)) := do
  let ⟨hdr,hs,ht⟩ ← sameMapped v src ws layers a 16
  let f := v.format
  let k := f.read hdr 8 4
  let ⟨b,bs,bt⟩ ← sameMapped v src ws layers (a+16) (f.word*k)
  let ⟨bloom⟩ ← demand (b.data.all (· == 0) = true) "GNU hash has live bloom bits"
  return ⟨by
    intro limit
    simp only [f,k] at bt bs
    unfold MappedVersym.gnuLookup
    simp only [ht,hs,bind,Except.bind]
    split
    · rfl
    · cases need (_ && _) "invalid GNU hash bloom extent" <;>
        simp only [pure,Except.pure,bt,bs,bloom,ite_true]⟩
end Patchelf.Elf.ClassView.RuntimePathStop
