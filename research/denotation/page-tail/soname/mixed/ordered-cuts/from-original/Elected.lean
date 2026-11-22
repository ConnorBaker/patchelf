import Feasible
open Patchelf Elf ClassView Encoder Writer CLI MappedPathSet
namespace OriginalField

theorem reinsert {xs : Array α} (row : xs[i]?=some a) :
    (xs.eraseIdxIfInBounds i).insertIdxIfInBounds i a=xs := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp row
  have pos : i≤(xs.eraseIdx i bound).size := by simp;omega
  apply Array.ext_getElem?;intro n
  simp only [Array.eraseIdxIfInBounds, dif_pos bound, Array.insertIdxIfInBounds, dif_pos pos,
    Array.getElem?_insertIdx,Array.getElem?_eraseIdx]
  split <;> rename_i lt
  · simp
  · split <;> rename_i eq
    · subst n;simp [row];omega
    · have a : ¬n-1<i := by omega
      have b : n-1+1=n := by omega
      simp [a,b]

theorem grid {l : ElfFile} {d i : Nat} {area : Span} {rs : Array DynEntry} {row : DynEntry}
    (h : table l i=some (d,area,i,rs,row)) :
    ∃ hd : d<l.sections.size, l.sections[d].content=.dynamic rs ∧
      l.sections[d].offset.val=area.pos ∧ rs[i]?=some row ∧ area.len=rs.size*16 := by
  cases idx:l.dynamicIdx with
  | none => simp [table,idx] at h
  | some k =>
    cases sec:l.sections[k]? with
    | none => simp [table,idx,sec] at h
    | some header =>
      cases arr:l.dynamic with
      | none => simp [table,idx,arr] at h
      | some t =>
        cases cell:t[i]? with
        | none => simp [table,idx,arr,cell] at h
        | some v =>
          simp [table,idx,sec,arr,cell] at h
          obtain ⟨rfl,rfl,rfl,rfl⟩ := h
          obtain ⟨h,same⟩ := Array.getElem?_eq_some_iff.mp sec
          obtain ⟨i,hi,b,shape⟩ := l.dynamic_eq_some_elim _ arr
          have eq : i=k := Option.some.inj (hi.symm.trans idx)
          subst i
          exact ⟨h,shape,congrArg (fun s : Elf.Section => s.offset.val) same,cell,rfl⟩
end OriginalField
