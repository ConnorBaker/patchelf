import SourceOperands

open Editor Header Dynamic Acquisition FileReading
open private Image Reference Operand Image.operandTable Image.dynamicOperands Image.operandAbi Image.symbolOperands from Editor.Dynamic
open private emptyPool held from WheelOperands
open private wordRows sitesOf fields wanted from SourceOperands

namespace Wheel.Origin

private theorem shared (a : Option α) (f : α → Option β) (g : α → Option γ)
    (h : ∀ x, (f x).isSome → (g x).isSome) : (a >>= f).isSome → (a >>= g).isSome := by
  cases a with | none => simp | some x => exact h x

private theorem guard (a : Option α) (f : α → Option β) (p : Prop) (h : ∀ x : α, (f x).isSome → p) :
    (a >>= f).isSome → p := by cases a with | none => simp | some x => exact h x

private theorem checked (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]

private theorem versionAdmission (src : ByteArray) (ws : Writes) (v : Image) (head : ByteArray)
    (kind ptr num : Nat) (rows : List (Versions.Named Nat)) :
    (versionFields src ws v head kind ptr num rows).isSome → (Wheel.versions src ws v head kind ptr num).isSome := by
  unfold versionFields Wheel.versions
  apply shared
  rintro ⟨choice,_,_⟩
  cases choice with
  | none => exact fun _ => rfl
  | some pair =>
    obtain ⟨sec,k⟩ := pair
    apply shared
    rintro ⟨ss,source⟩
    apply guard
    rintro ⟨sites,room,fits,stable⟩
    dsimp only [Area.stop] at room
    dsimp only
    rw [checked _ room]; dsimp only [bind,Option.bind]
    rw [checked _ fits]; dsimp only
    rw [checked _ stable]; dsimp only
    apply guard
    rintro ⟨filled⟩
    intro _
    subst ss
    simp [acquire,witness_ok filled,Except.toOption]

private theorem groupAdmission (src : ByteArray) (ws : Writes) (v : Image) (head : ByteArray)
    (kind ptr num : Nat) (op : Reference → Operand) (rs : List Reference) :
    (versionGroup src ws v head kind ptr num op rs).isSome → (Wheel.versions src ws v head kind ptr num).isSome := by
  unfold versionGroup
  apply guard
  intro _
  cases body : versionFields src ws v head kind ptr num _ with
  | none => simp
  | some ok => exact fun _ => versionAdmission src ws v head kind ptr num (wordRows op rs) (Option.isSome_iff_exists.mpr ⟨ok,body⟩)

private theorem bindPair (a : Option α) (b : Option β) (f : α → Option γ) (g : β → Option δ)
    (h : a.isSome → b.isSome) (k : ∀ x y, (f x).isSome → (g y).isSome) :
    (a >>= f).isSome → (b >>= g).isSome := by cases a <;> cases b <;> simp_all <;> apply k

theorem numericAdmission {src ws fresh rs old new k dyn} :
    (numericFromSource src ws fresh rs old new k dyn).isSome → (Wheel.operands src ws fresh).isSome := by
  unfold numericFromSource Wheel.operands
  apply shared
  rintro ⟨head,_,_⟩
  apply guard
  rintro ⟨_⟩
  apply shared
  rintro ⟨⟨⟩,_,_⟩
  apply shared
  rintro ⟨syms,_,_⟩
  apply guard
  rintro ⟨_⟩
  apply shared
  intro _
  apply bindPair
  · apply groupAdmission
  intro _ _
  apply bindPair
  · apply groupAdmission
  intro _ _ _
  rfl

end Wheel.Origin
