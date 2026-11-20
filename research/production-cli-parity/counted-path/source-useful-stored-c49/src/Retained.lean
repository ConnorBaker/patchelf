import ChoiceLaw
open Patchelf.Elf ClassView MappedPathSet
namespace CountedStored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] pathNameSource initialObjects retainRuntimeRelocations

theorem retainedOfCheck (h : check src s text force out mode = .ok out) :
    retainChanged src out = .ok () := by
  cases keep : retainChanged src out with
  | ok u => cases u; rfl
  | error e =>
    unfold check at h
    cases has : hasRequestRole s text <;> simp [has,need,bind,Except.bind,pure,Except.pure,keep] at h
    split at h <;> first | contradiction | skip
    split at h <;> first | contradiction | skip
    split at h <;> first | contradiction | skip
    split at h <;> first | contradiction | skip

theorem freshKept (h : checkRaw src s raw force out = .ok out) (changed : src ≠ out) :
    retainRuntimeRelocations src out = .ok () ∧
      ∃ vals, initialObjects src = .ok vals ∧ initialObjects out = .ok vals := by
  have retain : retainChanged src out = .ok () := by
    unfold checkRaw at h
    cases eq : check src s (raw.extract 0 (raw.data.findIdx (· == 0))) force out true with
    | error e => simp [eq,bind,Except.bind] at h
    | ok x =>
      exact retainedOfCheck ((check_sound eq).1 ▸ eq)
  have different : (out == src) = false := by simp [Ne.symm changed]
  simp only [retainChanged,different,Bool.false_eq_true,if_false,bind,Except.bind] at retain
  cases rel : retainRuntimeRelocations src out with
  | error e => simp [rel] at retain
  | ok u =>
    cases u
    refine ⟨rfl,?_⟩
    cases old : initialObjects src with
    | error e => simp [rel,old] at retain
    | ok a =>
      cases target : initialObjects out with
      | error e => simp [rel,old,target] at retain
      | ok b =>
        by_cases same : (a == b) = true
        · exact ⟨a,rfl,congrArg Except.ok (eq_of_beq same).symm⟩
        · simp only [rel,old,target,need,same] at retain
          contradiction
end CountedStored
#print axioms CountedStored.freshKept
