import Patchelf.Elf.MappedPathStop
open Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathStop
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView.StoredRunpath

/-- Every coordinate selected from every original role independently decodes
to its required surviving field or residual NULL tag on the same emitted file. -/
theorem mapped_fields (p : Plan) (src : ByteArray)
    (license : Licensed src (p.writes src) (p.reads src))
    {s : Span} (member : (s,n) ∈ p.cells) (fit : n < 256^s.len) :
    scalarAt p.format (emit src (p.writes src)) s = n := by
  apply Cell.decode (license := license)
  by_cases same : scalarAt p.format src s = n
  · apply Cell.retained _ same
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨(s,n),member,by simp [same]⟩
  · apply Cell.written _ fit
    exact List.mem_filterMap.mpr ⟨(s,n),member,by simp [same]⟩

theorem mapped_remove_fields (acquired : pathNameSource src = .ok (some source))
    (original : prepare src source = .ok p)
    (license : Licensed src (p.writes src) (p.reads src))
    (fit : ∀ c ∈ p.cells, c.2 < 256^c.1.len) :
    ∃ out, (do let some roles ← pathNameSource src | throw "missing AArch64 roles"
               remove src roles) = .ok out ∧
      ∀ c ∈ p.cells, scalarAt p.format out c.1 = c.2 := by
  exact ⟨_, remove_of_source acquired original license,
    fun c h => mapped_fields p src license h (fit c h)⟩
