import CrossAcquire
import CacheLiteral
import OriginalNoteResult
import RelocationOwner
import VersionEnrollment
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath
namespace CacheOriginalCommand
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def withEnrollment (src : ByteArray) (text dest file : String)
    (acquire : {e : ElfFile} → (a : Ready src e) →
      Except String (CacheRoles.SourcePair a)) :
    Except String {out // Publishes text dest file src out ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧
      ∃ s, pathNameSource src=.ok (some s) ∧ MappedPathSet.check src s text.toUTF8 true out=.ok out} := do
  let some ⟨pe,q⟩ := fullOutput src text.toUTF8 dest #[file] | throw "unavailable cache or fitting-source resources"
  let pair ← acquire q.b
  let s := pair.before
  let t := pair.after
  have seen := pair.oldRead
  have fresh := pair.newRead
  have geometry := pair.newView
  let ⟨ready⟩ ← occurrenceReady s text.toUTF8
  let some ⟨rt,live⟩ := q.b.rt.attach | throw "requires a runtime cache owner"
  let opt ← q.fitAt t fresh
  let objs ← CacheObject.sourcePlan src q.b.x.val q.b.valid q.b.n s t
  let ⟨values,orig⟩ ← StoredNeeded.marked (MappedPathSet.initialObjectsAt src s)
  let ⟨reloc⟩ ← Relocations.observed src q.b.x.val q.b.old q.b.v q.b.source q.b.realize.2.1 q.b.valid
  let _ : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  if h : MappedPathSet.hasRequestRole s text.toUTF8=true ∧
      src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183 ∧ (OS.qualify q).isSome=true ∧
      Literal text dest file then
    let versions ← CacheVersions.certify q.b s t pair.oldView geometry
    let out := emit (emit src q.b.x.val) q.a.f.plan.words
    return ⟨out,by
      obtain ⟨has,c,l,m,os,lit⟩ := h
      have ob := objs.result t rfl rfl rfl
      let p : PreEdit src (emit src q.b.x.val) s t q.b.n :=
        ⟨pair.meaning,pair.policies,versions.demand,versions.before,versions.after,
         versions.beforeImports.trans versions.afterImports.symm,reloc,values,orig,
         by simpa only [orig,Except.map] using ob⟩
      have same := Option.some.inj (Except.ok.inj (fresh.symm.trans opt.property.1))
      exact ⟨q.literal s live seen ready has ⟨c,l,m⟩ os lit opt (same ▸ p),q.valid,
        q.note_result live,
        s,seen,q.reopened s t q.parseOriginal live seen has opt same.symm p⟩⟩
  throw "source architecture, literal, opaque payload, or projected role resources unavailable"
end CacheOriginalCommand
#print axioms CacheOriginalCommand.withEnrollment
