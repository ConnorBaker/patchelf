import ComparisonCommand
import CacheModeQualified
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode

private theorem sameBind {x : Except String α} {f g : α → Except String β} {result : β}
    (h : (x >>= f) = .ok result) (cont : ∀ n, f n = .ok result → g n = .ok result) :
    (x >>= g) = .ok result := by
  cases x with
  | error e => cases h
  | ok v => exact cont v h

private theorem markedOK (h : e = Except.ok x) : marked e = .ok ⟨x,h⟩ := by cases h; rfl

attribute [local irreducible] pathNameSource validateBytes MappedPathSet.check PathVersionNeeds.check
  occurrenceReady initialObjectsAt Relocations.observedPair CacheObject.sourcePlan licensedBuild
  ResolutionCache.Projection.table CacheVersions.certifyWords

theorem withPair_preserves (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String)
    (pair : {pe : ParsedElf} → (q : FullOutput force src text.toUTF8 pe dest #[file]) →
      Licensed src (q.a.f.plan.words ++ q.b.x.val) [] → (v : View) →
      ResolutionCache.Projection.table src (q.a.f.plan.words ++ q.b.x.val)=.ok v → Except String
        ((s : PathNameSource) × (t : PathNameSource) × PLift
          (pathNameSource src=.ok (some s) ∧ pathNameSource (emit src (q.a.f.plan.words ++ q.b.x.val))=.ok (some t) ∧
           normalize t.meaning=setMeaning s.meaning text.toUTF8 force ∧ policies t=policies s))) {result : {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
      MappedPathSet.check src s text.toUTF8 force out=.ok out}} (h : withPair force producer src text dest file pair = .ok result) :
    directWithPair force producer src text dest file pair = .ok result := by
  unfold withPair at h
  unfold directWithPair
  split <;> rename_i choice
  all_goals simp only [choice] at h
  all_goals try contradiction
  rename_i pe q valid
  apply sameBind h
  rintro ⟨s,t,⟨before,after,meaning,policies⟩⟩ hs
  simp only at hs ⊢
  apply sameBind hs
  rintro ⟨ready⟩ hr
  split <;> rename_i cache
  all_goals simp only [cache] at hr
  all_goals try contradiction
  cases old : CacheVersions.certifyWords src (q.a.f.plan.words ++ q.b.x.val) valid s t with
  | error msg => simp only [old,bind,Except.bind] at hr; contradiction
  | ok reading =>
    simp only [old,bind,Except.bind] at hr
    rw [markedOK reading.check]
    exact hr
/-- The public source qualifier uses the same producer and pair election in both calls. -/
def directOriginalSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  directWithPair force (actualPhase force) src text dest file (fun q valid v h => sourceModePairAt q valid v h)

theorem originalSet_preserves (force : Bool) (src : ByteArray) (text dest file : String)
    {result : {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
      MappedPathSet.check src s text.toUTF8 force out=.ok out}} (h : originalSet force src text dest file = .ok result) :
    directOriginalSet force src text dest file = .ok result :=
  withPair_preserves _ _ _ _ _ _ _ h

/-- Keep the historical source predicate even though the new consumer checks the emitted image. -/
theorem oldSource_useful (force : Bool) (src : ByteArray) (text dest file : String)
    (ok : (originalSet force src text dest file).isOk = true) :
    ∃ r, directOriginalSet force src text dest file = .ok r ∧
      Publishes text dest file src r.val force ∧ validateBytes r.val = .ok () ∧ NoteResult src r.val ∧
      ∃ s, pathNameSource src = .ok (some s) ∧ MappedPathSet.check src s text.toUTF8 force r.val = .ok r.val := by
  cases old : originalSet force src text dest file with
  | error e => simp [old,Except.isOk,Except.toBool] at ok
  | ok r => exact ⟨r,originalSet_preserves _ _ _ _ _ old,r.property⟩

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.originalSet_preserves

#print axioms CacheFitImage.TwoMode.oldSource_useful
