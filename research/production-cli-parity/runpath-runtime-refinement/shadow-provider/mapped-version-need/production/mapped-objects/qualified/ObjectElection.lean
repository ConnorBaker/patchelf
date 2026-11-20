import ObjectRole
import Patchelf.Elf.ClassViewFrame
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded

private theorem loop_eq (xs : List α) {init : β} (left right : α → β → Except String (ForInStep β))
    (step : ∀ x ∈ xs, ∀ b, left x b = right x b) : forIn xs init left = forIn xs init right := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, step x (by simp)]
    cases right x init with
    | error => rfl
    | ok st => cases st with
      | done => rfl
      | yield b => exact ih (fun y hy => step y (by simp [hy]))

private theorem field_kept (src : ByteArray) (ws : Words) (f : Format) (s : Schema) (pos : Nat)
    (h : Licensed src ws [⟨pos,s.size⟩]) :
    f.field (emit src ws) s pos = f.field src s pos := by
  have fit := (h.2 _ List.mem_cons_self).1
  have bytes := emit_read h List.mem_cons_self
  funext slot
  rw [← f.field_bytes _ _ _ (by simpa using fit),← f.field_bytes _ _ _ fit,bytes]

def SymbolCellsCovered (v : View) (src : ByteArray) (ws : Words) (tab : ClassView.Section × Nat) : Prop :=
  (tab.1.kind != 2 && tab.1.kind != 11) = false →
    Licensed src ws [⟨v.shBase tab.2,v.format.sectionTable.size⟩] ∧
    ∀ j : Fin (tab.1.file.len/v.format.symbol.size),
      let pos := tab.1.file.pos+j.val*v.format.symbol.size
      let index := v.format.field src v.format.symbol pos .link
      Licensed src ws [⟨pos,v.format.symbol.size⟩] ∧
       ((v.format.field src v.format.symbol pos .info % 16 != 1 ||
         v.format.field src v.format.symbol pos .fileSize == 0 || index == 0) = false →
        index < v.sections.size → Licensed src ws [⟨v.shBase index,v.format.sectionTable.size⟩])

instance : Decidable (SymbolCellsCovered v src ws tab) := by unfold SymbolCellsCovered; infer_instance

theorem objectLocations_emitted (v : View) (src : ByteArray) (ws : Words)
    (cells : ∀ t ∈ v.sections.zipIdx.toList, SymbolCellsCovered v src ws t) :
    objectLocations v (emit src ws) = objectLocations v src := by
  unfold objectLocations
  simp only [bind_pure,← Array.forIn_toList]
  apply loop_eq
  intro tab ht acc
  by_cases skip : (tab.1.kind != 2 && tab.1.kind != 11) = true
  · simp [skip]
  · have hs := Bool.eq_false_iff.mpr skip
    obtain ⟨header,rows⟩ := cells tab ht hs
    simp only [hs,Bool.false_eq_true,↓reduceIte,emit_size,pure_bind,field_kept _ _ _ _ _ header]
    congr 1 <;> try rfl
    funext ignored
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    congr 1 <;> try rfl
    apply loop_eq
    intro j hj x
    have lt : j < tab.1.file.len/v.format.symbol.size := by simpa [Std.Legacy.Range.size] using hj
    obtain ⟨sym,owner⟩ := rows ⟨j,lt⟩
    dsimp only at sym owner
    rw [field_kept _ _ _ _ _ sym]
    let idx := v.format.field src v.format.symbol (tab.1.file.pos+j*v.format.symbol.size) .link
    by_cases inactive : (v.format.field src v.format.symbol (tab.1.file.pos+j*v.format.symbol.size) .info % 16 != 1 ||
      v.format.field src v.format.symbol (tab.1.file.pos+j*v.format.symbol.size) .fileSize == 0 || idx == 0) = true
    · simp only [idx] at inactive
      simp only [inactive,↓reduceIte]
    · by_cases valid : idx < v.sections.size
      · rw [field_kept _ _ _ _ _ (owner (Bool.eq_false_iff.mpr inactive) valid)]
      · have miss := getElem?_neg v.sections idx valid
        simp only [idx] at miss
        simp only [miss]
end Patchelf.Elf.NeededReplacement
