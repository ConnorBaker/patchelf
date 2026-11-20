import NoteMemoryView
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded

/-- Planned value of one byte in a source-elected pool, including the
    old value when no physical spelling write addresses it. -/
def poolCells (src : ByteArray) (ws : Words) (s : Span) : ByteArray :=
  ⟨Array.ofFn fun i : Fin s.len => (assigned ws (s.pos+i.val)).getD (src[s.pos+i.val]?.getD 0)⟩

private theorem emitted_byte {i : Nat} (fit : i < src.size) (valid : Licensed src ws []) :
    (emit src ws)[i]? = some ((assigned ws i).getD (src[i]?.getD 0)) := by
  cases hw : assigned ws i with
  | some b =>
    obtain ⟨⟨s,v⟩,member,hit⟩ := List.exists_of_findSome?_eq_some hw
    dsimp only at hit
    split at hit
    next le =>
      obtain ⟨hj,hb⟩ := getElem?_eq_some_iff.mp hit
      obtain ⟨fits,len,_⟩ := valid.1 (s,v) member
      dsimp only at fits len
      have step := congrArg (fun x : ByteArray => x[i-s.pos]?) (emit_word valid member)
      have bound := show i-s.pos < s.len by omega
      change ((emit src ws).extract s.pos (s.pos+s.len))[i-s.pos]? = v[i-s.pos]? at step
      rw [DormantFrame.extract_at _ _ _ _ (by omega), Nat.add_sub_of_le le, getElem?_pos v _ hj] at step
      simpa only [Option.getD_some,hb] using step
    next => contradiction
  | none =>
    let one : Span := ⟨i,1⟩
    have license : Licensed src ws [one] := by
      refine ⟨valid.1,?_⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      refine ⟨by simpa [one] using fit,?_⟩
      intro w hm j lo hi
      dsimp only [one] at lo hi
      have eq : w.1.pos+j.val=i := by omega
      have stored := (valid.1 w hm).2.2 j
      rw [eq,hw] at stored
      contradiction
    have step := congrArg (fun x : ByteArray => x[0]?) (emit_read license (s := one) (by simp))
    change ((emit src ws).extract i (i+1))[0]? = (src.extract i (i+1))[0]? at step
    simp only [DormantFrame.extract_at _ i (i+1) 0 (by omega),Nat.add_zero] at step
    simpa [fit] using step

theorem poolCells_emitted (valid : Licensed src ws []) (fit : s.pos+s.len ≤ src.size) :
    s.bytes (emit src ws) = poolCells src ws s := by
  apply ByteArray.ext_getElem
  · calc
      _ = s.len := by simp [Span.bytes,Nat.min_eq_left fit]
      _ = _ := by change _ = (Array.ofFn _).size; rw [Array.size_ofFn]
  · intro i hi _
    have inside : i < s.len := by simpa [Span.bytes,Nat.min_eq_left fit] using hi
    have loc : s.pos+i < src.size := by omega
    have value := emitted_byte loc valid
    have here : s.pos+i < (emit src ws).size := by simpa only [emit_size] using loc
    rw [getElem?_pos (emit src ws) (s.pos+i) here,Option.some.injEq] at value
    simpa [Span.bytes,poolCells,ByteArray.getElem_eq_getElem_data,
      Array.getElem_extract, Array.getElem_ofFn] using value
end Patchelf.Elf.NeededReplacement
