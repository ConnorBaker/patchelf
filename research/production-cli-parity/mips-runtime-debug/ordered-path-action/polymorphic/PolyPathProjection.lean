import TagLaw
namespace Patchelf.Elf.ClassView.ModeSource
theorem preserved (tag : Nat) (rows : Array (Nat × α)) :
    setPathRefs tag none rows = rows.map (tagOnly tag) := by
  unfold setPathRefs
  congr 1

theorem transport (f : α → β) (tag : Nat) (value : Option α) (rows : Array (Nat × α)) :
    (setPathRefs tag value rows).map (fun (k,x) => (k,f x)) =
      setPathRefs tag (value.map f) (rows.map (fun (k,x) => (k,f x))) := by
  simp only [setPathRefs,Array.map_map]
  congr 1
  funext ⟨k,x⟩
  cases value <;> cases h : pathTag k <;> simp [h]

theorem raw_read (pool : ByteArray) (rows : Array (Nat × Nat)) (mode : tag = 15 ∨ tag = 29) :
    refStrings pool (setPathRefs tag none rows) = setPathRefs tag none <$> refStrings pool rows := by
  have maps (α : Type) : (setPathRefs tag (none : Option α)) = Array.map (tagOnly tag) := funext (preserved tag)
  simpa only [maps] using tag_refs pool rows mode

#print axioms preserved
#print axioms transport
#print axioms raw_read
end Patchelf.Elf.ClassView.ModeSource
