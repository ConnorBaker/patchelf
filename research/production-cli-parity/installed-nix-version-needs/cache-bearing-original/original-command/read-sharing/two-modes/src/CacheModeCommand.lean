import CacheModeSinglePass
import CacheModePlan
import CacheModePair
import OriginalNoteResult
import RelocationOwner
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def withPair (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String)
    (pair : {pe : ParsedElf} → (q : FullOutput force src text.toUTF8 pe dest #[file]) →
      Licensed src (q.a.f.plan.words ++ q.b.x.val) [] → (v : View) →
      ResolutionCache.Projection.table src (q.a.f.plan.words ++ q.b.x.val)=.ok v → Except String
        ((s : PathNameSource) × (t : PathNameSource) × PLift
          (pathNameSource src=.ok (some s) ∧ pathNameSource (emit src (q.a.f.plan.words ++ q.b.x.val))=.ok (some t) ∧
           normalize t.meaning=setMeaning s.meaning text.toUTF8 force ∧ policies t=policies s))) :
    Except String {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
      MappedPathSet.check src s text.toUTF8 force out=.ok out} := do
  let some ⟨pe,q⟩ := plannedOutput force producer src text.toUTF8 dest #[file] | throw "cache or fitting resources unavailable"
  let ws := q.a.f.plan.words ++ q.b.x.val
  let ⟨valid⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "incompatible original assignments"
  let ⟨v,projected⟩ ← marked (ResolutionCache.Projection.table src ws)
  have root := (ResolutionCache.Projection.view_eq q.b.enough valid).trans projected
  let ⟨s,t,⟨old,opened,meaning,policy⟩⟩ ← pair q valid v projected
  let ⟨ready⟩ ← occurrenceReady s text.toUTF8
  let some ⟨rt,live⟩ := q.b.rt.attach | throw "missing original runtime cache"
  let versions ← CacheVersions.certifyWords src ws valid s t
  let obj ← CacheObject.sourcePlan src ws valid q.b.n s t
  let ⟨values,seen⟩ ← marked (initialObjectsAt src s)
  let ⟨obs⟩ ← Relocations.observedPair src ws q.b.old v q.b.source root valid
  let _ : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  let ⟨arch⟩ ← Patchelf.Research.Soname.demand (hasRequestRole s text.toUTF8=true ∧
      (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183) ∧
      (osPayloads q).isSome=true ∧ Literal text dest file) "literal or application profile unavailable"
  have objects := obj.result t rfl rfl rfl
  return ⟨emit src ws,by
    obtain ⟨_,_,tables,final⟩ := obs
    have pub := publishPair q ws rfl live old opened ready arch.1 arch.2.1 arch.2.2.1 arch.2.2.2
      meaning policy versions (tables.trans final.symm) tables seen (by simpa only [seen,Except.map] using objects)
    exact ⟨pub.1,by simpa only [emit_join] using q.valid,by simpa only [emit_join] using q.note_result live,s,old,pub.2⟩⟩
def qualifyCommand (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String) :=
  withPair force producer src text dest file (fun q valid v h => sourceModePairAt q valid v h)
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.withPair
