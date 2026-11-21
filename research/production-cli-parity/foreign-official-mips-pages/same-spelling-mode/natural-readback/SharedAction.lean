import TagLaw

namespace Patchelf.Elf.ClassView.ModeSource

theorem read_setPathRefs (pool : ByteArray) (rows : Array (Nat × Nat)) (mode : tag = 15 ∨ tag = 29) :
    refStrings pool (rows.map (tagOnly tag)) = setPathRefs tag none <$> refStrings pool rows :=
  tag_refs pool rows mode

end Patchelf.Elf.ClassView.ModeSource
