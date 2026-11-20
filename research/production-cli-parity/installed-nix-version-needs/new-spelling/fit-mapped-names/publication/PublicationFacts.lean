import CountedProof
open Patchelf.Elf ClassView MappedPathSet
namespace VersionSupport.Fitting
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] pathNameSource retainRuntimeRelocations initialObjectsAt PathVersionNeeds.check
set_option maxRecDepth 2048

theorem publication_facts {src out text : ByteArray} {source : PathNameSource} {force : Bool}
    (sourceRead : pathNameSource src = .ok (some source)) (changed : src ≠ out)
    (checked : MappedPathSet.check src source text force out = .ok out) :
    ∃ target, pathNameSource out = .ok (some target) ∧ hasRequestRole source text = true ∧
      normalize target.meaning = setMeaning source.meaning text force ∧
      PathVersionNeeds.check src source out target = .ok () ∧
      PathVersionNeeds.checkAfter src source out target [] {} = .ok () ∧
      retainRuntimeRelocations src out = .ok () ∧ ∃ before after,
        initialObjectsAt src source = .ok before ∧ initialObjectsAt out target = .ok after ∧
        (before == after) = true := by
  obtain ⟨_,target,opened,meaning,policy,versions⟩ := check_observed checked
  simp only [Bool.false_eq_true,if_false] at meaning
  have present : hasRequestRole source text = true := by
    cases h : hasRequestRole source text with
    | true => rfl
    | false => simp [MappedPathSet.check,h,need,bind,Except.bind] at checked
  cases retained : retainChanged src out with
  | error err =>
    simp [MappedPathSet.check,checkElected,present,opened,meaning,policy,retained,need,bind,Except.bind,pure,Except.pure] at checked
  | ok u =>
    have different : (out == src) = false := by simpa using Ne.symm changed
    simp only [retainChanged,different,Bool.false_eq_true,if_false,initialObjects,sourceRead,opened,
      bind,Except.bind] at retained
    cases relocation : retainRuntimeRelocations src out with
    | error err => simp [relocation] at retained
    | ok x =>
      cases old : initialObjectsAt src source with
      | error err => simp [relocation,old] at retained
      | ok a =>
        cases fresh : initialObjectsAt out target with
        | error err => simp [relocation,old,fresh] at retained
        | ok b =>
          have agree : (a == b) = true := by
            cases hit : a == b with
            | true => rfl
            | false => simp [relocation,old,fresh,hit,need] at retained
          exact ⟨target,opened,present,eq_of_beq meaning,versions,by
            simp [PathVersionNeeds.checkAfter,bind,Except.bind,pure,Except.pure,versions],
            by simp,a,b,rfl,fresh,agree⟩

end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.publication_facts
