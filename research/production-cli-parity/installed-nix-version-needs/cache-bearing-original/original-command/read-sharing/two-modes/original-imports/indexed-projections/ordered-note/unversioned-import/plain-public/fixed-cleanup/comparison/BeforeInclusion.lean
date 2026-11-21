import BeforeKeys
import OldBefore
open Patchelf Patchelf.Elf ClassView StoredNeeded MappedPathSet ResolutionCache.Phases
open Patchelf.Research Soname CacheRoles
namespace BeforeComparison
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000
attribute [local irreducible] pathNameSource policies PathNameSource.meaning crossSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem marked_ok {r : Except String α} (h : r = .ok x) :
    marked r = .ok ⟨x,h⟩ := by cases h; rfl
private theorem demand_ok [Decidable P] (h : P) (why : String) :
    demand P why = .ok ⟨h⟩ := by simp only [demand,dif_pos h,pure,Except.pure]

theorem checked_ok (a : Ready src e) (p s : PathNameSource)
    (fresh : pathNameSource (emit src a.x.val) = .ok (some p))
    (read : pathNameSource src = .ok (some s)) (meaning : s.meaning=p.meaning)
    (policy : policies s=policies p) (keys : needRows s=needRows p) :
    CacheFitImage.TwoMode.sourceBefore a p fresh = .ok ⟨s,read,meaning,policy⟩ := by
  have agrees : (s.meaning == p.meaning) = true ∧ policies s = policies p ∧
      CacheFitImage.TwoMode.needRows s = CacheFitImage.TwoMode.needRows p :=
    ⟨by rw [meaning]; exact beq_self_eq_true _,policy,keys⟩
  unfold CacheFitImage.TwoMode.sourceBefore
  rw [marked_ok read]
  dsimp only [bind,Except.bind]
  rw [demand_ok agrees]
  rfl

theorem old_included (a : Ready src e) (p : PathNameSource)
    (fresh : pathNameSource (emit src a.x.val) = .ok (some p)) (s)
    (run : oldSourceBefore a p fresh = .ok s) :
    CacheFitImage.TwoMode.sourceBefore a p fresh = .ok s := by
  cases cross : crossSource a with
  | ok c =>
    have same : c.after = p := Option.some.inj (Except.ok.inj (c.newRead.symm.trans fresh))
    have keys := cross_keys a c cross
    have useful := checked_ok a p c.before fresh c.oldRead (c.meaning.trans (congrArg (·.meaning) same))
      (c.policies.trans (congrArg policies same)) (by simpa only [same,needRows] using keys)
    have eq : s.val = c.before := by
      simpa only [oldSourceBefore,cross,pure,Except.pure,Except.toOption,Option.map,Option.some.injEq] using
        (congrArg (fun r => r.toOption.map Subtype.val) run).symm
    have se : s = ⟨c.before,c.oldRead,c.meaning.trans (congrArg (·.meaning) same),c.policies.trans (congrArg policies same)⟩ :=
      Subtype.ext eq
    simpa only [se] using useful
  | error why =>
    unfold oldSourceBefore at run
    rw [cross] at run
    obtain ⟨⟨value,original⟩,_,run⟩ := bind_success run
    cases value with
    | none => cases run
    | some before =>
      obtain ⟨⟨kept⟩,_,run⟩ := bind_success run
      have useful := checked_ok a p before fresh original (beq_iff_eq.mp kept.1) kept.2.1 kept.2.2.1
      have eq : s.val = before := congrArg Subtype.val (Except.ok.inj run).symm
      have se : s = ⟨before,original,beq_iff_eq.mp kept.1,kept.2.1⟩ := Subtype.ext eq
      simpa only [se] using useful
end BeforeComparison
#print axioms BeforeComparison.old_included
