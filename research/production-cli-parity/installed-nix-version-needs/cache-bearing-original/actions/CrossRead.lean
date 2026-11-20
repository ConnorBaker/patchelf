import CacheObjectCheck
import CacheOS
import ForcedPublish
import Relocations
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open MappedPathSet OriginalComparison.ForceCLI Patchelf.Research.FreshPath
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem version_chain (s t z : PathNameSource) (src clean out : ByteArray)
    (neq : clean ≠ out) (left : PathVersionNeeds.atSource src s = .ok d)
    (right : PathVersionNeeds.atSource clean t = .ok d)
    (imports : PathVersionNeeds.importsAt src s d = PathVersionNeeds.importsAt clean t d)
    (fit : PathVersionNeeds.check clean t out z = .ok ()) :
    PathVersionNeeds.check src s out z = .ok () := by
  by_cases same : src = out
  · subst out; exact PathVersionNeeds.check_identity _ _ _
  have a : (out == src)=false := by simpa using Ne.symm same
  have b : (out == clean)=false := by simpa using Ne.symm neq
  simpa only [PathVersionNeeds.check,PathVersionNeeds.compareReadings,a,b,Bool.false_eq_true,
    if_false,left,right,bind,Except.bind,imports] using fit

theorem relocation_chain (src clean out : ByteArray) (changed : clean ≠ out)
    (observed : relocationViews src View.i386ProgramRoles DirectRelocations.sample =
      relocationViews clean View.i386ProgramRoles DirectRelocations.sample)
    (fit : retainRuntimeRelocations clean out = .ok ()) :
    retainRuntimeRelocations src out = .ok () := by
  by_cases same : src = out
  · simp [retainRuntimeRelocations,same,pure,Except.pure]
  have a : (src == out)=false := by simpa using same
  have b : (clean == out)=false := by simpa using changed
  unfold retainRuntimeRelocations at fit ⊢
  dsimp only at fit ⊢
  unfold DirectRelocations.sample at observed
  simpa only [a,b,Bool.false_eq_true,if_false,observed] using fit

theorem FullOutput.phase (debug : Bool) (q : FullOutput src text pe dest #[file])
    (old : pathNameSource src = .ok (some s)) (ready : OccurrenceReady s text)
    (arch : src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183)
    (os : ∃ u v, osPathPayloads src = .ok u ∧ osPathPayloads (emit (emit src q.b.x.val) q.a.f.plan.words) = .ok v ∧ (u == v)=true)
    (out : ByteArray) (physical : out = emit (emit src q.b.x.val) q.a.f.plan.words)
    (diff : src ≠ out) (check : MappedPathSet.check src s text true out = .ok out)
    (w w' : Void IO.RealWorld) (rd : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    flagFile (args text dest #[file]) (singleOptions dest debug) ⟨file⟩ w =
      (do output ⟨dest⟩ out; warning src out) w' := by
  subst out
  obtain ⟨z,opened,has,meaning,_,ver,rel,obj⟩ := VersionSupport.Fitting.publication_facts old diff check
  obtain ⟨elect,goal,effect⟩ := ready.facts old check
  have native : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [arch.1,arch.2.1];rfl
  have low := publish text dest #[file] ⟨file⟩ (singleOptions dest debug) src _ s z arch.1 arch.2.1
    arch.2.2 diff ready.plain elect has opened (goal.trans (congrArg Except.ok meaning.symm)) ver obj os rel
  exact (preferred text dest #[file] _ ⟨file⟩ src _ s native old (q.requested debug) effect w w' rd).trans (congrFun low w')

theorem checkedAcross (s t : PathNameSource) (src clean out text : ByteArray)
    (old : pathNameSource src = .ok (some s)) (mid : pathNameSource clean = .ok (some t))
    (changed : clean ≠ out) (different : src ≠ out)
    (has : hasRequestRole s text = true) (meaning : s.meaning=t.meaning)
    (policy : policies s=policies t)
    (before : PathVersionNeeds.atSource src s = .ok d) (after : PathVersionNeeds.atSource clean t = .ok d)
    (imports : PathVersionNeeds.importsAt src s d = PathVersionNeeds.importsAt clean t d)
    (sample : relocationViews src View.i386ProgramRoles DirectRelocations.sample =
      relocationViews clean View.i386ProgramRoles DirectRelocations.sample)
    (objectFrame : ∀ z, pathNameSource out = .ok (some z) → ∃ pre post,
      initialObjectsAt src s=.ok pre ∧ initialObjectsAt out z=.ok post ∧ retainObjectValues src out pre post=.ok ())
    (fit : MappedPathSet.check clean t text true out = .ok out) :
    MappedPathSet.check src s text true out = .ok out := by
  obtain ⟨z,hz,_,_,_,_,rel,_⟩ := VersionSupport.Fitting.publication_facts mid changed fit
  obtain ⟨_,z',hz',hm,hp,hv⟩ := check_observed fit
  rw [hz] at hz'
  obtain rfl := Option.some.inj (Except.ok.inj hz')
  obtain ⟨x,y,hx,hy,hxy⟩ := objectFrame z hz
  have ver := version_chain s t z src clean out changed before after imports hv
  have keep := relocation_chain src clean out changed sample rel
  have ne : (out == src) = false := by simpa using Ne.symm different
  simp only [Bool.false_eq_true,if_false] at hm
  simp [MappedPathSet.check,checkElected,has,hz,meaning,policy,hm,hp,retainChanged,ne,
    initialObjects,old,hx,hy,hxy,keep,ver,need,bind,Except.bind,pure,Except.pure]

end Patchelf.Elf.ResolutionCache.Phases
