import DynamicValidity
import Registered
open Patchelf Elf OriginalField CLI ClassView
namespace CutValidity

private theorem ends {rs : Array DynEntry} (t : Terminal rs) (i : Nat) (hi : i<rs.size) :
    rs[i].tag=.null ↔ i=rs.size-1 := by
  obtain ⟨_,last,only⟩ := t
  exact ⟨only i hi,fun e => e ▸ last⟩

/-- An active row may move across any other active rows. Last-null and numerical
    reference validity do not distinguish those layouts. -/
theorem move {rs : Array DynEntry} {i k : Nat} {row : DynEntry}
    (term : Terminal rs) (cell : rs[i]?=some row) (active : row.tag≠.null)
    (legal : k<(rs.eraseIdxIfInBounds i).size) :
    let out := (rs.eraseIdxIfInBounds i).insertIdxIfInBounds k row
    Terminal out ∧ ∀ ds, Bound rs ds → Bound out ds := by
  obtain ⟨hi,atI⟩ := Array.getElem?_eq_some_iff.mp cell
  have earlier : i<rs.size-1 := by
    have neq : i≠rs.size-1 := fun p => active (atI ▸ (ends term i hi).mpr p)
    omega
  simp only [Array.eraseIdxIfInBounds,dif_pos hi,Array.size_eraseIdx] at legal ⊢
  let keep := rs.eraseIdx i hi
  have kh : k<keep.size := by simpa [keep] using legal
  change Terminal (keep.insertIdxIfInBounds k row) ∧ ∀ ds, Bound rs ds → Bound (keep.insertIdxIfInBounds k row) ds
  rw [Array.insertIdxIfInBounds,dif_pos (Nat.le_of_lt kh)]
  let out := keep.insertIdx k row (Nat.le_of_lt kh)
  change Terminal out ∧ ∀ ds, Bound rs ds → Bound out ds
  have n : out.size=rs.size := by simp only [out,keep,Array.size_insertIdx,Array.size_eraseIdx];omega
  have key (j : Nat) (hj : j<out.size) : out[j].tag=.null ↔ j=out.size-1 := by
    change ((rs.eraseIdx i hi).insertIdx k row _)[j].tag=.null ↔ _
    rw [Array.getElem_insertIdx, n]
    split
    · rw [Array.getElem_eraseIdx]; split <;> rw [ends term] <;> omega
    · split
      · simp [active];omega
      · rw [Array.getElem_eraseIdx]; split <;> rw [ends term] <;> omega
  constructor
  · have nz : 0<out.size := by omega
    exact ⟨nz,(key _ (by omega)).mpr rfl,fun j h => (key j h).mp⟩
  · intro ds refs j hj hr
    have mem := (Array.mem_insertIdx.mp (Array.getElem_mem hj))
    change out[j]=row ∨ out[j]∈keep at mem
    obtain eq|rest := mem
    · rw [←atI] at eq
      rw [eq] at hr ⊢
      exact refs i hi hr
    · obtain ⟨idx,h,_,eq⟩ := Array.mem_eraseIdx_iff_getElem.mp rest
      rw [←eq] at hr ⊢
      exact refs idx h hr

theorem cut_valid (l : ElfFile) (d i k : Nat) (rs : Array DynEntry) (area : Span) (row : DynEntry)
    (accepts : Nat → Bool) (elected : table l i=some (d,area,i,rs,row))
    (valid : l.IsValid) (active : row.tag≠.null) (chosen : choose i (rs.eraseIdxIfInBounds i).size accepts=some k) :
    (cutImage l d rs i k row accepts).IsValid := by
  obtain ⟨hi,old,_,selected,_⟩ := grid elected
  have views : l.dynamicIdx=some d ∧ l.dynamic=some rs := by
    cases a : l.dynamicIdx with
    | none => simp [table,a] at elected
    | some n =>
      cases b : l.sections[n]? with
      | none => simp [table,a,b] at elected
      | some sec =>
        cases c : l.dynamic with
        | none => simp [table,a,c] at elected
        | some rows =>
          cases v : rows[i]? <;> simp [table,a,b,c,v] at elected
          exact ⟨congrArg some elected.1,congrArg some elected.2.2.1⟩
  cases hit : accepts i with
  | true => rw [show cutImage l d rs i k row accepts=l by simp [cutImage,hit]];exact valid
  | false =>
    rw [show cutImage l d rs i k row accepts=_ from if_neg (by rw [hit];decide)]
    have found : ((List.range (rs.eraseIdxIfInBounds i).size).find? accepts)=some k := by simpa [choose,hit] using chosen
    have legal := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have tr := move (valid.dynamic_wf.1 rs views.2) selected active legal
    exact dynamic_valid l d _ _ valid hi old views.1 tr.1
      fun ds hp => tr.2 ds (valid.dynamic_wf.2 rs ds views.2 hp)
end CutValidity
#print axioms CutValidity.move
#print axioms CutValidity.cut_valid
