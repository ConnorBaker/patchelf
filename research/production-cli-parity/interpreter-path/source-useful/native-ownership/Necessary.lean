import NoteMemoryView

namespace Patchelf.Research.InterpreterPlacement
open Elf Elf.ClassView

/-- Every visible octet is forced at its physical address by the production
    kernel-facing reader, as is the terminating zero. -/
theorem located (out wanted : ByteArray) (v : View) (p : Segment)
    (first : v.segments.find? (·.kind == 3) = some p)
    (read : v.kernelInterpreter out = .ok wanted) :
    (∀ j < wanted.size, out[p.file.pos+j]? = wanted[j]?) ∧
      out[p.file.pos+wanted.size]? = some 0 := by
  let w := p.file.bytes out
  have found : (StringTable.mk w).lookup 0 = some wanted := by
    unfold View.kernelInterpreter at read
    rw [first] at read
    by_cases extent : (p.file.within out.size && 2 ≤ p.file.len && p.file.len ≤ 4096 &&
        out[p.file.pos+p.file.len-1]? == some 0) = true
    · cases stop : (StringTable.mk w).lookup 0 with
      | none => simp [extent,← show w = p.file.bytes out from rfl,stop,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
      | some b =>
        have eq : b = wanted := by simpa [extent,← show w = p.file.bytes out from rfl,stop,Bind.bind,Except.bind,Pure.pure,Except.pure] using read
        exact congrArg some eq
    · simp [extent,Bind.bind,Except.bind] at read
  obtain ⟨stop,pathBytes⟩ := StringTable.lookup_window found
  simp only [Nat.zero_add] at stop pathBytes
  obtain ⟨bound,_⟩ := getElem?_eq_some_iff.mp stop
  have len : wanted.size < p.file.len := by
    change wanted.size < (out.extract p.file.pos (p.file.pos+p.file.len)).size at bound
    simp only [ByteArray.size_extract] at bound
    omega
  have physical (j : Nat) (bound : j < p.file.len) : w[j]? = out[p.file.pos+j]? :=
    DormantFrame.extract_at _ _ _ _ (by omega)
  refine ⟨?_,(physical _ len).symm.trans stop⟩
  intro j hj
  have atByte := congrArg (fun x : ByteArray => x[j]?) pathBytes
  change (w.extract 0 wanted.size)[j]? = wanted[j]? at atByte
  rw [DormantFrame.extract_at _ _ _ _ (by omega)] at atByte
  simpa [physical _ (Nat.lt_trans hj len)] using atByte

/-- If two consumers request unequal values at one source offset, every
    successful realization retaining that byte must elect another PT_INTERP address. -/
theorem must_move (src out wanted : ByteArray) (old j : Nat) (v : View) (p : Segment)
    (first : v.segments.find? (·.kind == 3) = some p)
    (read : v.kernelInterpreter out = .ok wanted) (inside : j < wanted.size)
    (keep : out[old+j]? = src[old+j]?) (conflict : src[old+j]? ≠ wanted[j]?) :
    p.file.pos ≠ old := by
  intro same
  have demanded := (located out wanted v p first read).1 j inside
  rw [same,keep] at demanded
  exact conflict demanded

#print axioms must_move
end Patchelf.Research.InterpreterPlacement
