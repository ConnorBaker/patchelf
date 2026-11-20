import CacheModeSinglePass
import BuildInclusion
import CacheModeQualified
import CacheModePair
import OriginalNoteResult
import RelocationOwner
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def previousWithPair (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String)
    (pair : {pe : ParsedElf} → (q : FullOutput force src text.toUTF8 pe dest #[file]) →
      Licensed src (q.a.f.words ++ q.b.x.val) [] → (v : View) →
      ResolutionCache.Projection.table src (q.a.f.words ++ q.b.x.val)=.ok v → Except String
        ((s : PathNameSource) × (t : PathNameSource) × PLift
          (pathNameSource src=.ok (some s) ∧ pathNameSource (emit src (q.a.f.words ++ q.b.x.val))=.ok (some t) ∧
           normalize t.meaning=setMeaning s.meaning text.toUTF8 force ∧ policies t=policies s))) :
    Except String {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
      MappedPathSet.check src s text.toUTF8 force out=.ok out} := do
  let some ⟨⟨pe,q⟩,valid⟩ := previousBuild force producer src text.toUTF8 dest #[file] | throw "cache or fitting resources unavailable"
  let ws := q.a.f.words ++ q.b.x.val
  have root : view (emit src ws) = .ok q.b.v := by simpa only [emit_join] using q.noteWords.values.1
  let ⟨s,t,⟨old,opened,meaning,policy⟩⟩ ← pair q valid q.b.v ((ResolutionCache.Projection.view_eq q.b.enough valid).symm.trans root)
  let ⟨ready⟩ ← occurrenceReady s text.toUTF8
  let some ⟨rt,live⟩ := q.b.rt.attach | throw "missing original runtime cache"
  let ⟨(),versions⟩ ← marked (PathVersionNeeds.check src s (emit src ws) t)
  let obj ← CacheObject.sourcePlan src ws valid q.b.n s t
  let ⟨values,seen⟩ ← marked (initialObjectsAt src s)
  let ⟨obs⟩ ← Relocations.observedPair src ws q.b.old q.b.v q.b.source root valid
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
def previousSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  previousWithPair force (actualPhase force) src text dest file (fun q valid v h => sourceModePairAt q valid v h)

set_option maxRecDepth 4096 in
theorem keep_published (h : previousSet force src text dest file = .ok w) :
    originalSet force src text dest file = .ok w := by
  unfold previousSet previousWithPair at h
  cases old : previousBuild force (actualPhase force) src text.toUTF8 dest #[file] with
  | none => simp only [old] at h; cases h
  | some p =>
    have now := build_accepts p old
    unfold originalSet qualifyCommand withPair
    simpa only [old,now] using h
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.keep_published
