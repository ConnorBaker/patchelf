import CacheModeGuards
import CacheModePhase
import CacheModeLiteral
import LiteralPublication
import VersionCheck
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem publishPair (q : FullOutput force src text.toUTF8 pe dest #[file]) (ws : Words)
    (schedule : ws=q.a.f.plan.words ++ q.b.x.val) (live : q.b.rt=some rt)
    (before : pathNameSource src=.ok (some s)) (after : pathNameSource (emit src ws)=.ok (some t))
    (ready : OccurrenceReady s text.toUTF8) (has : hasRequestRole s text.toUTF8=true)
    (arch : src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183)
    (os : (osPayloads q).isSome=true) (lit : Literal text dest file)
    (meaning : normalize t.meaning=setMeaning s.meaning text.toUTF8 force)
    (policy : policies t=policies s) (versions : CacheVersions.Readings src (emit src ws) s t)
    (rel : relocationViews src View.i386ProgramRoles DirectRelocations.sample =
      relocationViews (emit src ws) View.i386ProgramRoles DirectRelocations.sample)
    (tables : relocationViews src View.i386ProgramRoles DirectRelocations.sample = .ok (fmt,[tab]))
    (orig : initialObjectsAt src s=.ok obj)
    (objects : initialObjectsAt (emit src ws) t=.ok (CacheObject.shift q.b.n obj)) :
    Publishes text dest file src (emit src ws) force ∧ MappedPathSet.check src s text.toUTF8 force (emit src ws)=.ok (emit src ws) := by
  subst ws
  rw [←emit_join] at after versions rel objects ⊢
  let out := emit (emit src q.b.x.val) q.a.f.plan.words
  have neq : (out == src)=false := by simpa [out] using Ne.symm q.different
  have vr : PathVersionNeeds.check src s out t = .ok () := versions.check
  have rr : retainRuntimeRelocations src out = .ok () :=
    DirectRelocations.retain_eq_sample _ _ tables (rel.symm.trans tables)
  have keep := q.object_check q.parseOriginal live obj
  have ch : MappedPathSet.check src s text.toUTF8 force out=.ok out := by
    have present : hasRequestRole s text.toByteArray=true := by simpa using has
    simp [MappedPathSet.check,checkElected,present,meaning,policy,retainChanged,neq,
      initialObjects,before,after,orig,objects,CacheObject.shift_checker,keep,rr,vr,need,bind,Except.bind,pure,Except.pure,out]
  refine ⟨?_,ch⟩
  cases h : osPayloads q with
  | none => simp [h] at os
  | some keep =>
    obtain ⟨raw,path,name,named,h,short,ver,replace,sw,op⟩ := lit
    exact CacheFitImage.TwoMode.literal text dest file _ _ force raw path name named h short ver replace sw op
      (fun debug _ _ read => q.phase debug before ready arch keep.down _ rfl q.different ch _ _ read)
end CacheFitImage.TwoMode
