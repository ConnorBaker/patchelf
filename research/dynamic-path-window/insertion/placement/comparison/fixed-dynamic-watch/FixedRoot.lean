import DynamicPrefixTransport
namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore
/-- If the retained word at the required terminal slot is nonzero, no amount of
additional table capacity allows a successful first-NULL scan of this length. -/
theorem fixed_root_obstruction (nonzero : occupied.1.val ≠ 0)
    (retained : ((Schema.readRow order (dynamic .elf64) (offset+required*16)).run target).value =
      .ok occupied) (success : dynamicPrefix target order offset fuel = .ok rows) :
    rows.length ≠ required := by
  intro count
  obtain ⟨_,stop,zero,read⟩ := dynamicPrefix_terminal success
  rw [count] at read
  cases Except.ok.inj (read.symm.trans retained)
  exact nonzero zero
end ElfDenotation.UsefulConstruction
