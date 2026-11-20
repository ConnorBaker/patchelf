import Public136
import SourceDomain
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Elf.ClassView.NeededRoleRows Patchelf.Research.NeededPublic
namespace VersionWord.Joint.Comparison
theorem source_resource (ok : (qualify src).isOk) : Resource src := by
  unfold qualify at ok
  cases ho : owner src with
  | error e => simp [ho,Bind.bind,Except.bind,Except.isOk,Except.toBool] at ok
  | ok o =>
    rw [ho] at ok
    change (Except.bind _ _).isOk = true at ok
    cases hr : record (interpret src) with
    | error e => simp [hr,Except.bind,Bind.bind,Except.isOk,Except.toBool] at ok
    | ok obs =>
      cases hf : realize src swap o obs.val obs.property with
      | error e => simp [hr,hf,Except.bind,Bind.bind,Except.isOk,Except.toBool] at ok
      | ok f =>
        cases hw : cacheWinners src swap o with
        | error e => simp [hr,hf,hw,Except.bind,Bind.bind,Except.isOk,Except.toBool] at ok
        | ok p =>
          by_cases valid : Licensed src f.words p.spans ∧ (src[4]? == some 1 || src[5]? == some 2) = true
          · cases spell : spelling with
            | error e => simp [hr,hf,hw,needProof,valid,spell,Except.bind,Bind.bind,Except.isOk,Except.toBool] at ok
            | ok s =>
              cases n : effectivePairs swap o.source.dependencies with
              | nil => simp [hr,hf,hw,needProof,valid,spell,n,Except.bind,Bind.bind,Except.isOk,Except.toBool] at ok
              | cons x xs =>
                cases xs with
                | nil => simp [hr,hf,hw,needProof,valid,spell,n,Except.bind,Bind.bind,Except.isOk,Except.toBool] at ok
                | cons y rest => exact ⟨o,ho,obs,hr,f,hf,p.spans,p.original,valid,⟨s.down.first,s.down.second,s.down.dest⟩,x,y,rest,n⟩
          · simp only [hr,hf,hw,needProof,dif_neg valid,Except.bind,Bind.bind,Except.isOk,Except.toBool,Bool.false_eq_true] at ok
end VersionWord.Joint.Comparison
#print axioms VersionWord.Joint.Comparison.source_resource
