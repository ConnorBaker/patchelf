import PlanPrior
import Bridge
import JointVariant
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode

attribute [local irreducible] pathNameSource validateBytes MappedPathSet.check PathVersionNeeds.check
  occurrenceReady initialObjectsAt Relocations.observedPair CacheObject.sourcePlan licensedBuild licensedVariant
  ResolutionCache.Projection.table CacheVersions.certifyWords

theorem jointWithPair_preserves (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String)
    (pair : {pe : ParsedElf} → (q : FullOutput force src text.toUTF8 pe dest #[file]) →
      Licensed src (q.a.f.plan.words ++ q.b.x.val) [] → (v : View) →
      ResolutionCache.Projection.table src (q.a.f.plan.words ++ q.b.x.val)=.ok v → Except String
        ((s : PathNameSource) × (t : PathNameSource) × PLift
          (pathNameSource src=.ok (some s) ∧ pathNameSource (emit src (q.a.f.plan.words ++ q.b.x.val))=.ok (some t) ∧
           normalize t.meaning=setMeaning s.meaning text.toUTF8 force ∧ policies t=policies s))) {result : {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
      MappedPathSet.check src s text.toUTF8 force out=.ok out}} (h : withPair force producer src text dest file pair = .ok result) :
    jointWithPair force producer src text dest file pair = .ok result := by
  have direct := withPair_preserves force producer src text dest file pair h
  unfold directWithPair at direct
  unfold jointWithPair
  cases p : licensedBuild force producer src text.toUTF8 dest #[file] with
  | none => rw [p] at direct; cases direct
  | some picked =>
    rw [p] at direct
    rw [licensedVariant_prior p]
    exact direct

def joinedOriginalSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  jointWithPair force (actualPhase force) src text dest file (fun q valid v h => sourceModePairAt q valid v h)

theorem joined_preserves (force : Bool) (src : ByteArray) (text dest file : String)
    {result : {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
      MappedPathSet.check src s text.toUTF8 force out=.ok out}} (h : originalSet force src text dest file = .ok result) :
    joinedOriginalSet force src text dest file = .ok result :=
  jointWithPair_preserves _ _ _ _ _ _ _ h

/-- Keep the historical source predicate even though the new consumer checks the emitted image. -/
theorem historicalSource_useful (force : Bool) (src : ByteArray) (text dest file : String)
    (ok : (originalSet force src text dest file).isOk = true) :
    ∃ r, joinedOriginalSet force src text dest file = .ok r ∧
      Publishes text dest file src r.val force ∧ validateBytes r.val = .ok () ∧ NoteResult src r.val ∧
      ∃ s, pathNameSource src = .ok (some s) ∧ MappedPathSet.check src s text.toUTF8 force r.val = .ok r.val := by
  cases old : originalSet force src text dest file with
  | error e => simp [old,Except.isOk,Except.toBool] at ok
  | ok r => exact ⟨r,joined_preserves _ _ _ _ _ old,r.property⟩

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.joined_preserves
#print axioms CacheFitImage.TwoMode.historicalSource_useful
