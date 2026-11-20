import RelocationPath
namespace Patchelf.Elf.ClassView.RelocationReads

/-- All PT_DYNAMIC segments are absent or empty. None of their tags is read. -/
theorem no_active (parsed : view src = .ok v)
    (inactive : v.segments.zipIdx.toList.filter (fun x => x.1.kind == 2 && x.1.file.len != 0) = []) :
    observeRuntimeRelocations src observe = .ok (v.format,#[]) := by
  rw [actual_factored]
  unfold modelRuntimeRelocations
  simp only [parsed,bind,Except.bind]
  rw [← Array.forIn_toList]
  let q := fun (x : Segment × Nat) => x.1.kind == 2 && x.1.file.len != 0
  rw [filteredLoop _ q _ (by
    rintro ⟨s,i⟩ h b
    have skip : (s.kind != 2 || s.file.len == 0) = true := by
      by_cases k : s.kind=2 <;> by_cases l : s.file.len=0 <;> simp_all [q]
    simp only [skip,if_true])]
  rw [show v.segments.zipIdx.toList.filter q = _ from inactive]
  rfl

/-- Ancillary sizes and strides are not consulted for a missing role pointer. -/
theorem no_pointers (get : Nat → Nat → Except String ByteArray) (observe : Format → Nat → RelocationTable → α) (absent : ∀ t ∈ [7,17,23,36], relocationField rows t = .ok none) :
    runtimeRelocationTables f rows get observe = .ok #[] := by
  simp [runtimeRelocationTables,relocationCoordinates,absent 7 (by decide),absent 17 (by decide),
    absent 23 (by decide),absent 36 (by decide),List.forIn_cons,List.forIn_nil,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem active_without_roles (a : Active src v row) (absent : ∀ t ∈ [7,17,23,36], relocationField row t = .ok none)
    (observe : Format → Nat → RelocationTable → α) : observeRuntimeRelocations src observe = .ok (v.format,#[]) := by
  rw [read_at _ _ _ _ _ _ a.read a.owner a.atOwner a.live a.entries,no_pointers _ observe absent]
  rfl
end Patchelf.Elf.ClassView.RelocationReads
