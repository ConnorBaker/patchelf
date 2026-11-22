import CoupledFile

open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
namespace CoupledAdd
attribute [local irreducible] pathNameSource addPathRequest? parse appendNoDefs namedAppendIndex? MappedPathSet.objectProtectionAt

theorem coupled_read {src a s arg} (acquired : coupledAdd? a src=some (s,arg)) :
    pathNameSource src = .ok (some s) := by
  unfold coupledAdd? at acquired
  obtain ⟨arg',_,h⟩ := Option.bind_eq_some_iff.mp acquired
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pe,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨req,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases req with
  | perRole _ _ _ => cases h
  | uniform set =>
    obtain ⟨role,read,h⟩ := Option.bind_eq_some_iff.mp h
    cases role with
    | none => cases h
    | some actual =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      have same : actual=s := congrArg Prod.fst (Option.some.inj h)
      cases eq : pathNameSource src <;> simp_all [Except.toOption]

theorem agree (a b : Original src arg dest path) :
    a.parsed=b.parsed ∧ a.r.original=b.r.original ∧ a.text=b.text := by
  have p := Except.ok.inj (a.source.symm.trans b.source)
  have v := Except.ok.inj (a.r.originalView.symm.trans b.r.originalView)
  have r := a.request
  rw [p,b.request] at r
  have set : a.set=b.set := (AddPathRequest.uniform.inj (Option.some.inj r)).symm
  have op := a.operand
  rw [set,b.operand] at op
  exact ⟨p,v,(Option.some.inj op).symm⟩
end CoupledAdd
