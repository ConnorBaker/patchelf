import Patchelf.Elf.ClassSymbolVersions
namespace Patchelf.Research.ClearLaw
open Elf Elf.ClassView Elf.StoredNeeded

private theorem paired {s : SymbolVersionSource} (h : s.names[i]? = some name) :
    (name,i) ∈ s.names.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using h)

private theorem no_words {s : SymbolVersionSource} {wanted : List ByteArray}
    (miss : ∀ name ∈ s.names, wanted.contains name = false) :
    s.words wanted = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨name,i⟩ member
    obtain ⟨h,eq⟩ := List.mem_zipIdx' member
    have hn : name ∈ s.names.toList := eq ▸ List.getElem_mem h
    simp [miss name (by simpa using hn)]

theorem absent (read : symbolVersionSource src = .ok s)
    (miss : ∀ name ∈ s.names, wanted.contains name = false) :
    clearSymbolVersionsBytes src wanted = .ok src := by
  have empty := no_words miss
  cases wanted <;> simp [clearSymbolVersionsBytes,read,empty,bind,Except.bind,pure,Except.pure]

theorem useful (read : symbolVersionSource src = .ok s)
    (resources : s.resources src wanted = .ok reads)
    (license : Licensed src (s.words wanted) reads) :
    clearSymbolVersionsBytes src wanted = .ok (emit src (s.words wanted)) := by
  cases wanted with
  | nil => rw [no_words (s := s) (wanted := []) (fun _ _ => rfl)]; rfl
  | cons n ns =>
    cases eq : s.words (n::ns) with
    | nil => simp [clearSymbolVersionsBytes,read,eq,emit,bind,Except.bind,pure,Except.pure]
    | cons w ws =>
      simp [clearSymbolVersionsBytes,read,eq,resources,show Licensed src (w::ws) reads by simpa [eq] using license,
        bind,Except.bind,pure,Except.pure]

variable {s : SymbolVersionSource} {wanted : List ByteArray}

private theorem member_resources (resources : s.resources src wanted = .ok reads)
    (mem : cell ∈ s.reads wanted) : cell ∈ reads := by
  unfold SymbolVersionSource.resources at resources
  cases h : objectLocationsWith s.view src (256 ^ s.view.format.word) false with
  | error e => simp [h,bind,Except.bind] at resources
  | ok objects =>
    simp [h,bind,Except.bind,pure,Except.pure] at resources
    exact resources ▸ List.mem_append_left _ mem

theorem cells (h : s.names[i]? = some name)
    (resources : s.resources src wanted = .ok reads)
    (license : Licensed src (s.words wanted) reads) :
    (s.cell i).bytes (emit src (s.words wanted)) =
      if wanted.contains name then encode s.view.format 2 1 else (s.cell i).bytes src := by
  cases hit : wanted.contains name with
  | true =>
    apply emit_word license
    exact List.mem_filterMap.mpr ⟨(name,i),paired h,by simp [hit]⟩
  | false =>
    apply emit_read license
    apply member_resources resources
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨(name,i),paired h,by simp [hit]⟩)

theorem selected_value (h : s.names[i]? = some name) (hit : wanted.contains name = true)
    (resources : s.resources src wanted = .ok reads)
    (license : Licensed src (s.words wanted) reads) :
    index s.view.format ((s.cell i).bytes (emit src (s.words wanted))) = 1 := by
  rw [cells h resources license,if_pos hit]
  exact index_encode (by decide)
theorem clear_read (read : symbolVersionSource src = .ok s)
    (h : s.names[i]? = some name) (hit : wanted.contains name = true)
    (resources : s.resources src wanted = .ok reads)
    (license : Licensed src (s.words wanted) reads) :
    ∃ out, clearSymbolVersionsBytes src wanted = .ok out ∧
      s.view.format.read ((s.cell i).bytes out) 0 2 = 1 := by
  refine ⟨_,useful read resources license,?_⟩
  rw [cells h resources license,if_pos hit]
  generalize s.view.format = f
  obtain ⟨wide,msb⟩ := f
  cases wide <;> cases msb <;> decide +kernel

theorem object_bytes (read : symbolVersionSource src = .ok s)
    (objects : objectLocationsWith s.view src (256 ^ s.view.format.word) false = .ok os)
    (member : o ∈ os) (file : o.file = some span)
    (resources : s.resources src wanted = .ok reads)
    (license : Licensed src (s.words wanted) reads) :
    ∃ out, clearSymbolVersionsBytes src wanted = .ok out ∧ span.bytes out = span.bytes src := by
  refine ⟨_,useful read resources license,emit_read license ?_⟩
  simp [SymbolVersionSource.resources,objects,bind,Except.bind,pure,Except.pure] at resources
  exact resources ▸ List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,member,file⟩)

theorem empty_request (src : ByteArray) : clearSymbolVersionsBytes src [] = .ok src := rfl

end Patchelf.Research.ClearLaw
