import PublicInclusion
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private theorem bind_keeps {r s : Except ε α} {k : α → Except ε β}
    (keep : ∀ x, r=.ok x → s=.ok x) (good : r >>= k = .ok out) : s >>= k = .ok out := by
  cases h : r with
  | error why => simp only [h,bind,Except.bind] at good; cases good
  | ok x => simp only [keep x h,bind,Except.bind]; simpa only [h,bind,Except.bind] using good
theorem both_keep (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String)
    (oldPair newPair : {pe : ParsedElf} → (q : FullOutput force src text.toUTF8 pe dest #[file]) →
      Licensed src (q.a.f.words ++ q.b.x.val) [] → (v : View) →
      ResolutionCache.Projection.table src (q.a.f.words ++ q.b.x.val)=.ok v → Except String
        ((s : PathNameSource) × (t : PathNameSource) × PLift
          (pathNameSource src=.ok (some s) ∧ pathNameSource (emit src (q.a.f.words ++ q.b.x.val))=.ok (some t) ∧
           normalize t.meaning=setMeaning s.meaning text.toUTF8 force ∧ policies t=policies s)))
    (inc : ∀ {pe} (q : FullOutput force src text.toUTF8 pe dest #[file]) valid v projected x,
       oldPair q valid v projected = .ok x → newPair q valid v projected = .ok x)
    {w : {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧ NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧ MappedPathSet.check src s text.toUTF8 force out=.ok out}}
    (old : previousWithPair force producer src text dest file oldPair = .ok w) :
    withPair force producer src text dest file newPair = .ok w := by
  unfold previousWithPair at old
  unfold withPair
  cases form : previousBuild force producer src text.toUTF8 dest #[file] with
  | none => simp only [form] at old; cases old
  | some p =>
    have cur := build_accepts p form
    rcases p with ⟨⟨pe,q⟩,valid⟩
    simp only [form] at old
    simp only [cur]
    exact bind_keeps (inc q valid _ _) old
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.both_keep
