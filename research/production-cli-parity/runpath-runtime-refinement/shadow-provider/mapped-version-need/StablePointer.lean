import Patchelf.Elf.MappedRequirements
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.MappedVersym

theorem scan_feasible :
    (scan layers count test).isSome ↔ ∃ l ∈ layers, ∃ i < count l, test l i := by
  simp [scan, List.isSome_findSome?, ← Std.Iter.find?_toList, Std.Rco.toList_iter,
    ← List.range_eq_toList_rco, List.isSome_find?]

theorem scan_elects {address} (h : scan layers count test = some address) :
    ∃ l ∈ layers, ∃ i < count l, test l i ∧ address = l.fileVA.pos+2*i := by
  obtain ⟨l,hl,hfound⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨i,hit,rfl⟩ := Option.map_eq_some_iff.mp hfound
  rw [← Std.Iter.find?_toList, Std.Rco.toList_iter, ← List.range_eq_toList_rco] at hit
  exact ⟨l,hl,i,List.mem_range.mp (List.mem_of_find?_eq_some hit),List.find?_some hit,rfl⟩

theorem storedPointer_useful
    (allowed : pointerAllowed v origins ptr = true)
    (phase : phaseExclusions v bs layers origins = .ok excluded)
    (resource : ∃ l ∈ layers, ∃ i < slotCount bs.size l, selected bs excluded alignment first accept l i) :
    ∃ l ∈ layers, ∃ i < slotCount bs.size l,
      selected bs excluded alignment first accept l i ∧
      storedPointer bs v layers origins ptr alignment first accept =
        .ok (emit bs [(ptr,encode v.format 4 (l.fileVA.pos+2*i))]) := by
  have live := scan_feasible.mpr resource
  obtain ⟨address,ha⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨l,hl,i,hi,yes,rfl⟩ := scan_elects ha
  exact ⟨l,hl,i,hi,yes,by simp [storedPointer,allowed,phase,ha,need,Bind.bind,Except.bind,pure,Except.pure]⟩

#print axioms storedPointer_useful

open Patchelf.Elf.MappedRequirements

local instance : ReflBEq Span where
  rfl := by rintro ⟨p,n⟩; change (p == p && n == n) = true; simp

theorem sourceChain_accepts
    {v : View} (header : v.runtimeOrigin (some layers) src addr 16 = .ok ⟨pos,16⟩)
    (read : readChain v src layers ⟨pool⟩ addr = .ok entries)
    (observed : (meaning [entries] [] == expected) = true) :
    acceptsChain v src layers pool expected pos addr = some (entries.flatMap (·.reads)) := by
  simp [acceptsChain,header,read,observed,guard,Bind.bind,Option.bind,pure,Except.toOption]

#print axioms sourceChain_accepts

/-- The chosen scalar actually decodes to the elected mapped address, and the
    old source observations named in the write license survive in the output. -/
theorem storedPointer_realizes
    (allowed : pointerAllowed v origins ptr = true)
    (phase : phaseExclusions v bs layers origins = .ok excluded)
    (resource : ∃ l ∈ layers, ∃ i < slotCount bs.size l, selected bs excluded alignment first accept l i)
    (license : ∀ l ∈ layers, ∀ i < slotCount bs.size l, selected bs excluded alignment first accept l i →
      Licensed bs [(ptr,encode v.format 4 (l.fileVA.pos+2*i))] reads) :
    ∃ out, storedPointer bs v layers origins ptr alignment first accept = .ok out ∧
      (∃ l ∈ layers, ∃ i < slotCount bs.size l, selected bs excluded alignment first accept l i ∧
        index v.format (ptr.bytes out) = l.fileVA.pos+2*i) ∧
      ∀ span ∈ reads, span.bytes out = span.bytes bs := by
  obtain ⟨l,hl,i,hi,yes,run⟩ := storedPointer_useful allowed phase resource
  have lic := license l hl i hi yes
  have under : l.fileVA.pos+2*i < 256^4 := by
    have h := yes
    simp only [selected, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  refine ⟨_,run,⟨l,hl,i,hi,yes,?_⟩,fun s hs => emit_read lic hs⟩
  rw [emit_word (b := encode v.format 4 (l.fileVA.pos+2*i)) lic (by simp), index_encode under]

#print axioms storedPointer_realizes
