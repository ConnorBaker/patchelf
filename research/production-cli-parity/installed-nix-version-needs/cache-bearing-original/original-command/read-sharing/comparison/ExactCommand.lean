import OriginalResourceCommand
import OldPair
import StageEq
import ModeEq
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage
private theorem mark_ok {p : Except String α} (h : p=.ok x) : marked p=.ok ⟨x,h⟩ := by cases h; rfl
theorem withPair_eq_original (src text dest file) (pair : {pe : ParsedElf} →
    (q : FullOutput src text.toUTF8 pe dest #[file]) → Licensed src (q.a.f.plan.words ++ q.b.x.val) [] →
      Except String ((s : PathNameSource) × (t : PathNameSource) × PLift
        (pathNameSource src=.ok (some s) ∧ pathNameSource (emit src (q.a.f.plan.words ++ q.b.x.val))=.ok (some t) ∧
          normalize t.meaning=setMeaning s.meaning text.toUTF8 true ∧ policies t=policies s)))
    (next : {pe : ParsedElf} → (q : FullOutput src text.toUTF8 pe dest #[file]) →
      Licensed src (q.a.f.plan.words ++ q.b.x.val) [] → (v : View) → ResolutionCache.Projection.table src (q.a.f.plan.words ++ q.b.x.val)=.ok v → _) (same : ∀ {pe} (q : FullOutput src text.toUTF8 pe dest #[file]) ok v h, @next pe q ok v h = pair q ok) :
    withPair src text dest file next = withPairOriginal src text dest file pair := by
  unfold withPair withPairOriginal
  rw [←samePlannedOutput]
  cases input : plannedOutput src text.toUTF8 dest #[file] with
  | none => rfl
  | some value =>
    obtain ⟨pe,q⟩ := value
    apply bind_congr; rintro ⟨valid⟩
    apply bind_congr; rintro ⟨v,projected⟩
    dsimp only
    rw [same q valid v projected]
    apply bind_congr; rintro ⟨s,t,⟨old,opened,meaning,policy⟩⟩
    apply bind_congr; rintro ⟨ready⟩
    cases live : q.b.rt.attach with
    | none => rfl
    | some hit =>
      obtain ⟨rt,live'⟩ := hit
      apply bind_congr; intro versions
      apply bind_congr; intro obj
      apply bind_congr; rintro ⟨values,seen⟩
      rw [←Relocations.observed_eq_original]
      unfold Relocations.observed
      cases z : Relocations.observedPair src _ q.b.old v q.b.source
          ((ResolutionCache.Projection.view_eq q.b.enough valid).trans projected) valid with
      | error => rfl
      | ok witness =>
        obtain ⟨⟨fmt,tab,tables,final⟩⟩ := witness
        simp only [mark_ok tables,Except.map,bind,Except.bind]
theorem qualifyCommand_eq_original (src text dest file) : qualifyCommand src text dest file =
    withPairOriginal src text dest file (fun q valid => CacheRoleMode.sourceModePair q valid) :=
  withPair_eq_original _ _ _ _ _ _ (fun q valid _ h => CacheRoleMode.modePair_eq q valid h)
end CacheFitImage
