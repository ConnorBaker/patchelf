import DirectBoundary
import SharedPoolReadback
namespace ElfDenotation.VersionWindowReplay
open Growth Growth.FormatSpec ScalarDescriptionProbe SharedFormat LocalRoles

/-- Successful terminated chains remain valid with surplus room. Only source-reached
steps require correspondence. Both old and new walks use the actual reader. -/
theorem walk_grow {α : Type} (s t : Nat → Nat → Except String (α × Nat))
    (offset remaining extra : Nat) (entries : List α)
    (success : SharedRelativeChain.walk width s offset remaining = .ok entries)
    (step : ∀ p r x, offset ≤ p → p+r ≤ offset+remaining → width ≤ r →
      s p r = .ok x → t p (r+extra) = .ok x) :
    SharedRelativeChain.walk width t offset (remaining+extra) = .ok entries := by
  induction remaining using Nat.strong_induction_on generalizing offset entries with
  | ind remaining ih =>
    rw [SharedRelativeChain.walk] at success ⊢
    split at success
    · next enough =>
      rw [dite_eq_left (show width ≤ remaining+extra ∧ offset+width ≤ 2^64 by omega)]
      cases h : s offset remaining with
      | error msg => simp [h,Bind.bind,Except.bind] at success
      | ok x =>
        have ht := step offset remaining x (by omega) (by omega) enough.1 h
        simp only [h,Bind.bind,Except.bind] at success
        simp only [ht,Bind.bind,Except.bind]
        split at success
        · next stop => simpa only [stop,dite_true] using success
        · next nonzero =>
          split at success
          · next forward =>
            simp only [dite_eq_right nonzero,dite_eq_left (show x.2 < remaining+extra by omega)]
            cases tailRead : SharedRelativeChain.walk width s (offset+x.2) (remaining-x.2) with
            | error msg => simp [tailRead] at success
            | ok tail =>
              have replayTail := ih (remaining-x.2) (by omega) (offset+x.2) tail tailRead
                (fun p r y lo hi room h => step p r y (by omega) (by omega) room h)
              rwa [show remaining+extra-x.2 = remaining-x.2+extra by omega,replayTail,←tailRead]
          · cases success
    · cases success

def BytesAgree (source target : Buffer) (base size : Nat) : Prop :=
  ∀ i : Nat, base ≤ i → i < base+size → target.byte i = source.byte i

theorem row_replay {R : Type} (decl : RowDecl R) (row : Schema.Values decl.schema)
    (observed : decl.read source order p = .ok row) (growth : source.size ≤ target.size)
    (agreement : BytesAgree source target base size)
    (start : base ≤ p) (stop : p+rowSize decl.schema ≤ base+size) :
    decl.read target order p = .ok row := by
  obtain ⟨raw,accepted⟩ := decl.read_facts source order p row observed
  have replay := (Schema.readRow order decl.schema p).replay source target row raw growth (by
    intro i m
    obtain ⟨lo,hi⟩ := Schema.readRow_support order decl.schema p source i m
    exact (agreement i (by omega) (by omega)).symm)
  have transported := (congrArg Outcome.value replay).trans raw
  simp only [RowDecl.read,transported,Bind.bind,Except.bind,accepted]
  rfl

abbrev Texts (s t : Buffer) (a b : Versions.Window) := ∀ i label,
  RoleCore.readText s a.offset a.size i = .ok label → RoleCore.readText t b.offset b.size i = .ok label

theorem text_rebase (s t : Buffer) (a b : Versions.Window) (grows : a.size ≤ b.size)
    (fits : b.offset+b.size ≤ t.size)
    (copy : ∀ i : Fin a.size, t.byte (b.offset+i.val) = s.byte (a.offset+i.val)) : Texts s t a b :=
  fun i text h => UsefulConstruction.readText_shift _ _ _ _ _ _ i text h grows fits copy

end ElfDenotation.VersionWindowReplay
