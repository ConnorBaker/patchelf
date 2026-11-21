module
public import Patchelf.CLI.PathOccurrences
import all Patchelf.Elf.Basic
@[expose] public section

open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView
open Patchelf.Elf.ClassView.MappedPathSet
namespace PackageRpath.Publication

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for PathNameMeaning

theorem visible_of_plain (text : ByteArray) (plain : text.data.contains 0 = false) :
    InterpSection.visible text = text := by
  have clean : StringTable.NoNullBytes text := by
    simpa [StringTable.NoNullBytes, Fin.forall_iff, Array.mem_iff_getElem] using plain
  simp [InterpSection.visible,StringTable.findNullFrom_none_of_noNullBytes text clean]

private theorem unitBind {x : Except ε Unit} {k : Unit → Except ε α} :
    (x >>= k) = .ok y ↔ x = .ok () ∧ k () = .ok y := by
  cases x <;> simp [bind, Except.bind]

private theorem needOk (b : Bool) (m : String) : need b m = .ok () ↔ b = true := by
  cases b <;> simp [need,pure,Except.pure,throw]

private theorem targetOfCheck (success : check src s text force out = .ok result) :
    ∃ t, pathNameSource out = .ok (some t) ∧ checkElected src s t text force out = .ok result := by
  obtain ⟨_,h⟩ := unitBind.mp success
  rcases eqn : pathNameSource out with e | _ | t <;> simp_all [bind, Except.bind, throw]

/-- For ordinary first-NUL text and at most one path per role, the final
    occurrence gate consumes the very same role check on the same bytes. -/
theorem occurrence_of_check (plain : text.data.contains 0 = false)
    (single : PathOccurrences.multiple s = false)
    (success : check src s text force out = .ok result) :
    PathOccurrences.check src s text force out = .ok out := by
  obtain ⟨t,fresh,checked⟩ := targetOfCheck success
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  simp [PathOccurrences.check,single,visible_of_plain text plain,fresh,PathOccurrences.checkCounted,
    noNul,checked,bind,Except.bind,pure,Except.pure]

/-- Invert the actual chooser check. Each later observer reuses the roles elected
    on its own bytes. On a changed file, retention also supplies the publication
    relation on object values, including its cache-erasure alternative. -/
theorem projections {src out result text : ByteArray} {s : PathNameSource} {force : Bool}
    (original : pathNameSource src = .ok (some s)) (changed : out ≠ src)
    (success : check src s text force out = .ok result) :
    ∃ t, pathNameSource out = .ok (some t) ∧ result = out ∧
      hasRequestRole s text = true ∧ normalize t.meaning = setMeaning s.meaning text force ∧
      retainRuntimeRelocations src out = .ok () ∧ PathVersionNeeds.checkAfter src s out t [] {} = .ok () ∧
      ∃ a b, initialObjectsAt src s = .ok a ∧ initialObjectsAt out t = .ok b ∧
        retainObjectValues src out a b = .ok () := by
  obtain ⟨t,eqn,h⟩ := targetOfCheck success
  unfold checkElected at h
  simp only [unitBind,needOk,Bool.false_eq_true,if_false] at h
  obtain ⟨req,meaning,_,ret,version,returned⟩ := h
  have final : out = result := Except.ok.inj returned
  have valid : PathVersionNeeds.checkAfter src s out t [] {} = .ok () := by
    simp [PathVersionNeeds.checkAfter,version,bind,Except.bind,pure,Except.pure]
  unfold retainChanged at ret
  simp only [beq_iff_eq,changed,if_false,unitBind] at ret
  obtain ⟨reloc,objects⟩ := ret
  simp only [initialObjects,original,eqn,bind,Except.bind] at objects
  refine ⟨t,eqn,final.symm,req,eq_of_beq meaning,reloc,valid,?_⟩
  rcases old : initialObjectsAt src s with e | a <;> simp [old] at objects
  rcases fresh : initialObjectsAt out t with e | b <;> simp [fresh] at objects
  exact ⟨a, b, rfl, rfl, objects⟩

end PackageRpath.Publication
