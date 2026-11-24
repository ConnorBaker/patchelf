import Init.Internal.Order.Basic
import NineRows
import PngPackage
open Editor Header Dynamic CachedSource Lean.Order
open private pngPlacement from PngPackage
namespace LengthPlacement

private abbrev included (x y : Option α) := x ⊑ y

private theorem build (src desc : ByteArray) (x y : ReusedCache.Placement src desc)
    (h : ∀ ps ss pt st m rs, included (x ps ss pt st m rs) (y ps ss pt st m rs)) :
    included (ReusedCache.buildWith src desc x) (ReusedCache.buildWith src desc y) := by
  unfold ReusedCache.buildWith
  repeat' (apply MonoBind.bind_mono_right; intro a)
  apply MonoBind.bind_mono_left
  apply h

variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
private theorem connected (src : ByteArray) (allowed : String) (eligible : ByteArray → m Bool) (s : σ)
    (hint readable : ByteArray → Bool) (x y : ∀ file d, ReusedCache.Placement file d)
    (h : ∀ file d ps ss pt st m rs, included (x file d ps ss pt st m rs) (y file d ps ss pt st m rs)) :
    included (connect src allowed eligible s hint readable x) (connect src allowed eligible s hint readable y) := by
  unfold connect
  repeat' (apply MonoBind.bind_mono_right; intro a)
  rcases a with ⟨_|ns,elected⟩
  · exact FlatOrder.rel.refl
  · apply MonoBind.bind_mono_right; intro d
    apply MonoBind.bind_mono_left
    apply build
    apply h

attribute [local irreducible] Comparison.previous freshPlace PngPlacement.resource resource
/-- The original package adapter with its chooser equation transported to the refactored allocator. -/
def literal (src desc : ByteArray) : ReusedCache.Placement src desc := fun ps ss pt st m rs => do
  let body := ResolutionNote.encode (format src) desc
  let md := [⟨0,(format src).headerSize⟩,pt,st]
  let ⟨p⟩ ← PngPlacement.resource src body.size ps ss md m rs
  return ⟨(524904,524904,PngPlacement.assignment src body),
    (agrees src body ps ss md m rs 4 none (some 4) false false).trans (p.choice body rfl)⟩

/-- Every complete package predicted with the literal geometry is returned unchanged. -/
theorem includesPackage (src : ByteArray) (allowed : String) (eligible hint readable : ByteArray → Bool)
    (pkg : Package src allowed (m := Id) eligible () hint readable) :
    connect (m := Id) src allowed eligible () hint readable literal = some pkg →
      CachedSource.png src allowed eligible hint readable = some pkg := by
  have le_of_eq {α} {x y : Option α} (h : x = y) : x ⊑ y := h ▸ FlatOrder.rel.refl
  have inclusion : connect (m := Id) src allowed eligible () hint readable literal ⊑
      CachedSource.png src allowed eligible hint readable := by
    apply connected
    intro file desc ps ss pt st m rs
    let md := [⟨0,(format file).headerSize⟩,pt,st]
    let body := ResolutionNote.encode (format file) desc
    unfold literal pngPlacement
    cases input : PngPlacement.resource file body.size ps ss md m rs with
    | none =>
      change included (Option.bind (PngPlacement.resource file body.size ps ss md m rs) _) _
      rw [input]
      exact FlatOrder.rel.bot
    | some p =>
      obtain ⟨q,hq,unchanged⟩ := includesNine file body.size ps ss md m rs p.down input
      change included (Option.bind (PngPlacement.resource file body.size ps ss md m rs) _)
        (Option.bind (resource file body.size ps ss md m rs) _)
      rw [input,hq]
      apply le_of_eq
      exact congrArg some (Subtype.ext (unchanged body rfl).symm)
  have sameSome {α} {x : α} {y : Option α} (le : some x ⊑ y) : y = some x := by cases le; rfl
  intro arrives
  exact sameSome (arrives ▸ inclusion)
end LengthPlacement
#print axioms LengthPlacement.includesPackage
