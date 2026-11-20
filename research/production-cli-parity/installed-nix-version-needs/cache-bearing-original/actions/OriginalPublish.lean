import FullFit
import CacheObjectFinish
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open MappedPathSet OriginalComparison.ForceCLI Patchelf.Research.FreshPath

theorem FullOutput.different (q : FullOutput src text pe dest files) :
    src ≠ emit (emit src q.b.x.val) q.a.f.plan.words := by
  intro same
  have hv : q.b.old = q.b.v := Except.ok.inj ((q.b.source.symm.trans (congrArg view same)).trans q.noteWords.values.1)
  have h := q.noteWords.values.2.1.trans q.b.realize.2.2.2
  rw [← same,←hv,q.b.beforeRead] at h
  exact q.b.changed (congrArg Array.size (Except.ok.inj h))

structure PreEdit (src clean : ByteArray) (s t : PathNameSource) (n : Nat) where
  meaning : s.meaning=t.meaning
  policy : policies s=policies t
  demand : PathVersionNeeds.Meaning
  before : PathVersionNeeds.atSource src s=.ok demand
  after : PathVersionNeeds.atSource clean t=.ok demand
  imports : PathVersionNeeds.importsAt src s demand = PathVersionNeeds.importsAt clean t demand
  relocs : relocationViews src View.i386ProgramRoles DirectRelocations.sample =
    relocationViews clean View.i386ProgramRoles DirectRelocations.sample
  value : InitialObjectMeaning
  original : initialObjectsAt src s=.ok value
  erased : initialObjectsAt clean t=.ok (CacheObject.shift n value)

/-- Compose the independently acquired original/erased source evidence with the
actual fitting phase and the final ordinary publication. -/
theorem FullOutput.publish (q : FullOutput src text pe dest #[file]) (s t : PathNameSource)
    (orig : parse src = .ok pe) (live : q.b.rt=some rt)
    (old : pathNameSource src=.ok (some s)) (ready : OccurrenceReady s text)
    (has : hasRequestRole s text=true)
    (arch : src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183)
    (os : (OS.qualify q).isSome=true)
    (tInfo : CheckedFit (emit src q.b.x.val) (emit (emit src q.b.x.val) q.a.f.plan.words) text) (tid : tInfo.val = t)
    (p : PreEdit src (emit src q.b.x.val) s t q.b.n)
    (debug : Bool) (w w' : Void IO.RealWorld) (rd : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    flagFile (args text dest #[file]) (singleOptions dest debug) ⟨file⟩ w =
      (do output ⟨dest⟩ (emit (emit src q.b.x.val) q.a.f.plan.words)
          warning src (emit (emit src q.b.x.val) q.a.f.plan.words)) w' := by
  obtain ⟨t0,mid,check,diff,ob,oi,fo⟩ := tInfo
  subst t
  let z := emit (emit src q.b.x.val) q.a.f.plan.words
  have oc : ∀ target, pathNameSource z=.ok (some target) → ∃ pre post,
      initialObjectsAt src s=.ok pre ∧ initialObjectsAt z target=.ok post ∧ retainObjectValues src z pre post=.ok () := by
    intro t' read
    have eq := Except.ok.inj (oi.symm.trans p.erased)
    exact ⟨p.value,CacheObject.shift q.b.n p.value,p.original,(fo _ read).trans (congrArg Except.ok eq),q.object_check orig live _⟩
  have complete := checkedAcross s t0 src _ _ text old mid diff q.different has p.meaning p.policy
    p.before p.after p.imports p.relocs oc check
  cases e : OS.qualify q with
  | none => simp [e] at os
  | some keep => exact q.phase debug old ready arch keep.down _ rfl q.different complete w w' rd

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.FullOutput.publish
