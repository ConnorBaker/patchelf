import Patchelf.Elf.ClassView
namespace Patchelf.Research.TableProjection
open Elf.ClassView

private theorem locate_origin (schema : Schema) (slot : Slot) (origin base : Nat) :
    schema.locate slot (origin+base) =
      let s := schema.locate slot base
      ⟨origin+s.pos,s.len⟩ := by
  induction schema generalizing base with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨label,width⟩
    by_cases h : (label == slot) = true
    · simp [Schema.locate,h]
    · simpa only [Schema.locate,h,Bool.false_eq_true,if_false,Nat.add_assoc] using ih (base+width)

private theorem locate_end (schema : Schema) (slot : Slot) (base : Nat) :
    (schema.locate slot base).pos + (schema.locate slot base).len ≤ base+schema.size := by
  induction schema generalizing base with
  | nil => simp [Schema.locate,Schema.size]
  | cons head tail ih =>
    rcases head with ⟨label,width⟩
    by_cases hit : (label == slot) = true
    · simp [Schema.locate,hit,Schema.size]
    · simpa [Schema.locate,hit,Schema.size,Nat.add_assoc] using ih (base+width)

private theorem loop_congr {m : Type → Type} [Monad m] {α β : Type} (xs : List α) (x : β)
    (f g : α → β → m (ForInStep β)) (step : ∀ a ∈ xs, ∀ b, f a b = g a b) :
    forIn xs x f = forIn xs x g := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [step a (by simp)]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield b => exact ih b (fun z hz => step z (by simp [hz]))

private theorem range_congr {m : Type → Type} [Monad m] {β : Type} (n : Nat) (x : β)
    (f g : Nat → β → m (ForInStep β)) (step : ∀ i < n, ∀ b, f i b = g i b) :
    forIn [:n] x f = forIn [:n] x g := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop_congr _ _ _ _ (fun i hi => step i (by simpa [Std.Legacy.Range.size] using hi))

private theorem read_bytes (f : Format) (a b : ByteArray) (p q width : Nat)
    (same : ∀ j < width, a[p+j]? = b[q+j]?) : f.read a p width = f.read b q width := by
  unfold Format.read
  congr 2
  apply range_congr
  intro i hi acc
  have j : f.digit width (width-1-i) < width := by unfold Format.digit; split <;> omega
  dsimp only
  rw [same _ j]

private theorem slice_read (f : Format) (src : ByteArray) (origin size pos width : Nat)
    (tableFit : origin+size ≤ src.size) (bound : pos+width ≤ size) :
    f.read ((Span.mk origin size).bytes src) pos width = f.read src (origin+pos) width := by
  apply read_bytes
  intro j small
  have loc : pos+j < ((Span.mk origin size).bytes src).size := by
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left tableFit]; omega
  have full : origin+pos+j < src.size := by omega
  rw [getElem?_pos ((Span.mk origin size).bytes src) (pos+j) loc,getElem?_pos src (origin+pos+j) full]
  simp only [Span.bytes,ByteArray.getElem_extract,Nat.add_assoc]

/-- All named fields of a row have their actual whole-file values when the
    row lies in the selected table. The scalar interpretation is shared for
    all classes, endiannesses and field widths. -/
theorem table_field (f : Format) (src : ByteArray) (schema : Schema) (origin size row : Nat)
    (tableFit : origin+size ≤ src.size) (rowFit : row+schema.size ≤ size) :
    f.field ((Span.mk origin size).bytes src) schema row = f.field src schema (origin+row) := by
  funext slot
  unfold Format.field
  rw [locate_origin]
  let s := schema.locate slot row
  change f.read _ s.pos s.len = f.read _ (origin+s.pos) s.len
  have bound := locate_end schema slot row
  change s.pos+s.len ≤ row+schema.size at bound
  exact slice_read f src origin size s.pos s.len tableFit (Nat.le_trans bound rowFit)
/-- The exact projected callback used for any row in either checked table. -/
theorem selected_row (f : Format) (src : ByteArray) (schema : Schema) (origin count : Nat)
    (fit : origin+count*schema.size ≤ src.size) (i : Fin count) :
    let base := origin+i.val*schema.size
    f.field ((Span.mk origin (count*schema.size)).bytes src) schema (base-origin) =
      f.field src schema base := by
  dsimp only
  rw [Nat.add_sub_cancel_left]
  apply table_field _ _ _ _ _ _ fit
  simpa [Nat.add_mul] using Nat.mul_le_mul_right schema.size i.isLt

end Patchelf.Research.TableProjection
