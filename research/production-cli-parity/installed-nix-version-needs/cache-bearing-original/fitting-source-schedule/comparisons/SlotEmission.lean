import OldSlot
namespace Patchelf.Elf.ClassView.MappedPathSet

theorem mode_eq (src : ByteArray) (s : PathNameSource) (area span : Span) (patch : ByteArray)
    (tables : List (PathNameRole × Span)) (frames : List Span) (tag : Nat) :
    writeVersionMode src s area span patch tables frames tag =
    Before.writeVersionMode src s area span patch tables frames tag := by
  unfold writeVersionMode versionModeSchedule Before.writeVersionMode
  simp only [bind_assoc, pure_bind]
  rfl

def previous (slot : VersionSlot src) : Before.VersionSlot src :=
  ⟨slot.stop,slot.span,slot.bytes,slot.reads,slot.tags,slot.licensed,slot.convert⟩

def previousSelected (s : { slot : VersionSlot src // SlotFrom area i was text slot }) :
    {slot : Before.VersionSlot src // Before.SlotFrom area i was text slot} :=
  ⟨previous s.val, s.property.shape, s.property.patch, s.property.cap, s.property.enrolled⟩

private theorem through (a : Except String α) (k : β → Except String δ) (p : γ → Except String δ)
    (f : α → Except String β) (g : α → Except String γ)
    (cont : ∀ x, (f x >>= k) = (g x >>= p)) :
    ((a >>= f) >>= k) = ((a >>= g) >>= p) := by cases a with
    | error _ => rfl
    | ok x => exact cont x

private theorem throughChoice (q : Prop) [Decidable q] (k : β → Except String δ) (p : γ → Except String δ)
    (f : q → Except String β) (g : q → Except String γ)
    (u : ¬q → Except String β) (v : ¬q → Except String γ)
    (yes : ∀ h, (f h >>= k) = (g h >>= p)) (no : ∀ h, (u h >>= k) = (v h >>= p)) :
    ((dite q f u) >>= k) = ((dite q g v) >>= p) := by by_cases h : q <;> simp [h,yes,no]

private theorem callback_eq (src : ByteArray) (s : PathNameSource) (area span : Span) (patch : ByteArray)
    (tables : List (PathNameRole × Span)) (frames : List Span) :
    writeVersionMode src s area span patch tables frames = Before.writeVersionMode src s area span patch tables frames :=
  funext (mode_eq src s area span patch tables frames)

theorem produced_eq (src : ByteArray) (area : Span) (i : Nat) (was text : ByteArray)
    (use : {slot : Before.VersionSlot src // Before.SlotFrom area i was text slot} → Except String α) :
    (versionSlotFrom src area i was text >>= fun z => use (previousSelected z)) =
    (Before.versionSlotFrom src area i was text >>= use) := by
  unfold versionSlotFrom Before.versionSlotFrom
  apply through; intro root
  rcases root with ⟨r,h⟩
  cases r with
  | none => rfl
  | some s =>
    repeat' (apply through; intro x)
    apply throughChoice
    · intro lic
      apply congrArg use
      apply Subtype.ext
      exact congrArg (Before.VersionSlot.mk _ _ _ _ _ _) (callback_eq _ _ _ _ _ _ _)
    · intro notLicensed; rfl
theorem selected_eq (src : ByteArray) (area : Span) (i : Nat) (was text : ByteArray) :
    (previousSelected <$> versionSlotFrom src area i was text) =
      Before.versionSlotFrom src area i was text := by
  simpa only [map_eq_pure_bind,bind_pure] using produced_eq src area i was text pure

theorem pathRows_convert_eq (src : ByteArray) (area : Span) (i : Nat) (was text : ByteArray)
    (tag : DynTag) :
    (versionSlotFrom src area i was text >>= fun z => z.val.convert tag.encodeU64.toNat) =
      (Before.versionSlotFrom src area i was text >>= fun z => z.val.convert tag.encodeU64.toNat) :=
  produced_eq src area i was text (fun z => z.val.convert tag.encodeU64.toNat)

end Patchelf.Elf.ClassView.MappedPathSet
#print axioms Patchelf.Elf.ClassView.MappedPathSet.produced_eq
