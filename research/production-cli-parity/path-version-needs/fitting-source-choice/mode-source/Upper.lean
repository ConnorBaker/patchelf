import Patchelf.CLI.PathRows
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded MappedPathSet
namespace OriginalComparison
private theorem nextStep {r : Option α} {f : α → Option β} (hit : r >>= f = some z) :
    ∃ x, r = some x ∧ f x = some z := by
  cases r with
  | none => contradiction
  | some a => exact ⟨a,rfl,hit⟩

private theorem listInv (xs : List Nat) (P : β → Prop) (f : Nat → β → Option (ForInStep β))
    (beginning : P first) (walk : forIn xs first f = some last)
    (pres : ∀ j a k, P a → f j a = some k → P k.value) : P last := by
  induction xs generalizing first with
  | nil => exact (Option.some.inj walk) ▸ beginning
  | cons j js ih =>
    rw [List.forIn_cons] at walk
    obtain ⟨k,h,next⟩ := nextStep walk
    have good := pres j first k beginning h
    cases k with
    | done => exact (Option.some.inj next) ▸ good
    | yield => exact ih good next

private theorem rangeInv (r : Std.Legacy.Range) (P : β → Prop) (f : Nat → β → Option (ForInStep β))
    (beginning : P first) (walk : forIn r first f = some last)
    (pres : ∀ j a k, P a → f j a = some k → P k.value) : P last := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at walk
  exact listInv _ _ _ beginning walk pres

def ComesFrom (src text : ByteArray) (area : Span) (i : Nat) (old : ByteArray) (slot : VersionSlot src) :=
  ∃ z, versionSlotFrom src area i old text = .ok z ∧ z.val = slot

theorem chosenOrigin (src text : ByteArray) (e : ElfFile) (v : ValidElfFile) (row : DynEntry)
    (pool : Elf.Section) (old : ByteArray) (idx : Nat)
    (poolIndex : e.dynstrIdx = some idx) (poolSource : e.sections[idx]? = some pool)
    (before : v.dynstr.toTable.lookup row.value.toNat = some old)
    {bounds : Nat × Nat} {slot : { a : VersionSlot src // ∃ area i old, SlotFrom area i old text a }}
    (selected : exclusiveSlotFrom? src e v row none (some text) = some (bounds,some slot)) :
    ComesFrom src text ⟨pool.offset.val,pool.encodedSize⟩ row.value.toNat old slot.val := by
  unfold exclusiveSlotFrom? at selected
  obtain ⟨pi,ip,h⟩ := nextStep selected
  rw [poolIndex] at ip
  cases ip
  obtain ⟨di,_,h⟩ := nextStep h
  obtain ⟨p,pp,h⟩ := nextStep h
  rw [poolSource] at pp
  cases pp
  obtain ⟨_,_,h⟩ := nextStep h
  obtain ⟨_,_,h⟩ := nextStep h
  obtain ⟨_,_,h⟩ := nextStep h
  obtain ⟨o,op,h⟩ := nextStep h
  rw [before] at op
  cases op
  iterate 11 obtain ⟨_,_,h⟩ := nextStep h
  obtain ⟨last,picked,h⟩ := nextStep h
  obtain ⟨_,_,h⟩ := nextStep h
  let P := fun (k : MProd (Option { a : VersionSlot src // ∃ b j was, SlotFrom b j was text a })
      (MProd Bool Nat)) => ∀ z, k.fst = some z →
      ComesFrom src text ⟨pool.offset.val,pool.encodedSize⟩ row.value.toNat old z.val
  have final : P last := by
    refine rangeInv _ P _ (fun _ bad => by cases bad) picked ?_
    intro j a k prev step
    obtain ⟨sec,_,step⟩ := nextStep step
    dsimp only at step
    have fromMint {x} (good : (versionSlotFrom src ⟨pool.offset.val,pool.encodedSize⟩
        row.value.toNat old text).toOption = some x) :
        ComesFrom src text ⟨pool.offset.val,pool.encodedSize⟩ row.value.toNat old x.val := by
      cases he : versionSlotFrom src ⟨pool.offset.val,pool.encodedSize⟩ row.value.toNat old text with
      | error err => rw [he] at good; contradiction
      | ok r => rw [he] at good; exact ⟨r,he,congrArg Subtype.val (Option.some.inj good)⟩
    split at step <;> obtain ⟨_,_,step⟩ := nextStep step
    all_goals
      try dsimp only at step
      split at step
      · split at step
        · obtain ⟨_,_,step⟩ := nextStep step
          cases Option.some.inj step
          exact prev
        · split at step
          · cases Option.some.inj step
            exact prev
          · obtain ⟨_,_,step⟩ := nextStep step
            obtain ⟨_,_,step⟩ := nextStep step
            obtain ⟨_,_,step⟩ := nextStep step
            try dsimp only at step
            split at step
            · obtain ⟨_,_,step⟩ := nextStep step
              obtain ⟨cert,acquired,step⟩ := nextStep step
              cases Option.some.inj step
              intro z equal
              cases equal
              exact fromMint acquired
            · obtain ⟨_,_,step⟩ := nextStep step
              cases Option.some.inj step
              exact prev
        · change none = some k at step
          contradiction
      · cases Option.some.inj step
        exact prev
  exact final slot (congrArg Prod.snd (Option.some.inj h))
end OriginalComparison
