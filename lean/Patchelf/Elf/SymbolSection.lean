/-
  SymbolSection — dynsym entries indexed by a StringSection.

  Symbol.st_name is zero for an unnamed symbol. Every other value
  indexes the linked string pool. The rest of
  Symbol (st_info, st_other, st_shndx, st_value, st_size) is preserved
  verbatim.
-/
module

public import Patchelf.Elf.StringSection
public import Patchelf.Elf.Basic

@[expose] public section

namespace Patchelf.Elf

open Patchelf.Elf (StringTable)

/-- An ELF symbol has no name at zero; a positive name index must be in the linked pool. -/
abbrev SymbolName (ds : StringSection) := {n : Nat // n = 0 ∨ n < ds.size}

def StringSection.symbolName (ds : StringSection) (name : SymbolName ds) : Option ByteArray :=
  if name.val == 0 then none else ds.toTable.lookup name.val

structure TypedSymbol (ds : StringSection) where
  st_name   : SymbolName ds
  st_info   : UInt8
  st_other  : UInt8
  st_shndx  : UInt16
  st_value  : UInt64
  st_size   : UInt64
  deriving Repr

/-- The `.dynsym` section.  Each named symbol indexes `ds`. -/
structure SymbolSection (ds : StringSection) where
  symbols : Array (TypedSymbol ds)
  deriving Repr

namespace SymbolSection

/-- Lift the symbols when `.dynstr` grows. -/
def rebase {ds ds' : StringSection} (h : StringSection.SizeLE ds ds')
    (s : SymbolSection ds) : SymbolSection ds' where
  symbols := s.symbols.map fun sym =>
    { sym with st_name := ⟨sym.st_name.val, sym.st_name.property.imp_right (fun lt => Nat.lt_of_lt_of_le lt h)⟩ }

/-- Rename a single symbol by index.  The new name's offset is typed. -/
def renameAt {ds : StringSection} (s : SymbolSection ds)
    (i : Nat) (newOff : Fin ds.size) : SymbolSection ds where
  symbols :=
    if h : i < s.symbols.size then
      s.symbols.set i { (s.symbols[i]'h) with st_name := ⟨newOff.val, Or.inr newOff.isLt⟩ } h
    else
      s.symbols

@[simp] theorem rebase_size {ds ds' : StringSection}
    (h : StringSection.SizeLE ds ds') (s : SymbolSection ds) :
    (s.rebase h).symbols.size = s.symbols.size := by
  unfold rebase; simp

@[simp] theorem renameAt_size {ds : StringSection}
    (s : SymbolSection ds) (i : Nat) (newOff : Fin ds.size) :
    (s.renameAt i newOff).symbols.size = s.symbols.size := by
  unfold renameAt
  split <;> simp

end SymbolSection
end Patchelf.Elf
