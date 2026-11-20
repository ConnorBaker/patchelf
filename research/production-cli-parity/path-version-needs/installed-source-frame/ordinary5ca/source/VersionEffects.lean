import CountedProof
import DemandSupport
open Patchelf.Elf ClassView MappedPathSet PathVersionNeeds
namespace VersionSupport
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance LawfulBEq for VersionReference.Request
deriving instance LawfulBEq for VersionReference.Binding
deriving instance LawfulBEq for PathVersionNeeds.Import

def VersionReads (src out : ByteArray) (s : PathNameSource) : Prop :=
  ∃ target m bindings, pathNameSource out = .ok (some target) ∧
    atSource src s = .ok m ∧ atSource out target = .ok m ∧
    importsAt src s m = .ok bindings ∧ importsAt out target m = .ok bindings

theorem versionReads_of_checked (changed : src ≠ out)
    (checked : MappedPathSet.check src s text force out = .ok out) : VersionReads src out s := by
  obtain ⟨_,target,read,_,_,v⟩ := check_observed checked
  have different : (out == src) = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    exact changed (eq_of_beq same).symm
  simp only [PathVersionNeeds.check,different,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure] at v
  cases a : atSource src s with
  | error => simp [a] at v
  | ok ma =>
    cases b : atSource out target with
    | error => simp [a,b] at v
    | ok mb =>
      simp only [a,b,compareReadings,bind,Except.bind] at v
      by_cases eq : ma = mb
      · subst mb
        cases c : importsAt src s ma with
        | error => simp [c,need,pure,Except.pure] at v
        | ok va =>
          cases d : importsAt out target ma with
          | error => simp [c,d,need,pure,Except.pure] at v
          | ok vb =>
            have e : va = vb := by
              by_cases h : va = vb
              · exact h
              · simp [c,d,h,need,pure,Except.pure] at v
            exact ⟨target,ma,va,read,a,b,c,e ▸ d⟩
      · simp [eq,need] at v
end VersionSupport
#print axioms VersionSupport.versionReads_of_checked
