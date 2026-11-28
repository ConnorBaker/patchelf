import Std.WP
import ElfTheory.LoadMapping
import Batteries.Data.List.Lemmas
open Std.WP Editor.Header ElfTheory.LoadMapping
private theorem strict (x : Option α) (Q : α → Prop) :
    Triple x True Q (fun _ => False) ↔ ∃ a, x = some a ∧ Q a := by
  cases x with
  | none => exact ⟨fun t => False.elim (t.le_wp trivial), fun ⟨_,eq,_⟩ => by cases eq⟩
  | some a => exact ⟨fun t => ⟨a,rfl,t.le_wp trivial⟩, fun ⟨_,eq,h⟩ => by cases eq; exact ⟨fun _ => h⟩⟩

private def tape := ByteArray.mk #[17]
private def load (permission : Nat) : Entry := ⟨0,1,⟨0,1⟩,0,1,permission,1,0⟩

example : (originalFiles? tape #[load 4] [4096] [⟨0,1⟩]).isSome = true := by decide
example : (originalFiles? tape #[load 1] [4096] [⟨0,1⟩]).isSome = false := by decide
example : ¬ Triple (originalFiles? tape #[load 4] [4096] [⟨0,1⟩]) True
    (fun fs => ∀ a ∈ fs, a.bytes (ByteArray.mk #[18]) = a.bytes tape) (fun _ => False) := by
  intro t
  obtain ⟨fs,eq,h⟩ := (strict ..).mp t
  change some [Area.mk 0 1] = some fs at eq
  cases eq
  exact (by decide : ¬ ((Area.mk 0 1).bytes (ByteArray.mk #[18]) = (Area.mk 0 1).bytes tape)) (h _ (by simp))

/-- An original grant exists exactly when every requested page piece is backed within the
    file and its effective permissions include the requested mask. -/
theorem has_receipt : (originalFiles? src before pages areas mask).isSome ↔
    ∀ piece ∈ pieces pages areas, ∃ flags pos,
      filePage? before piece.1 piece.2.1 piece.2.2 = some (flags,pos) ∧
      flags &&& mask = mask ∧ pos + (piece.2.2 - piece.2.1) ≤ src.size := by
  change (Option.isSome (α := List Area) ((pieces pages areas).mapM _)) ↔ _
  rw [List.isSome_mapM]
  apply forall_congr'; rintro ⟨q,lo,hi⟩
  apply forall_congr'; intro _
  change (do
    let (flags,pos) ← filePage? before q lo hi
    if flags &&& mask == mask && pos + (hi-lo) ≤ src.size then return Area.mk pos (hi-lo)
    else none).isSome ↔ _
  cases filePage? before q lo hi with
  | none => simp
  | some pair => rcases pair with ⟨flags,pos⟩; simp [Option.isSome_ite]; grind

