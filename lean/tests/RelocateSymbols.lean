import Patchelf.Elf.RelocateSymbols
open Patchelf.Elf Patchelf.Elf.Layout
private def owner (addr : Nat) : Section :=
  ⟨0,2,⟨addr⟩,⟨64⟩,0,0,⟨1⟩,⟨0⟩,.raw ShType.SHT_PROGBITS (by decide) (ByteArray.mk (Array.replicate 16 0))⟩
private def file (h : ElfHeader) (addr : Nat) : ElfFile :=
  ⟨h,#[],#[owner 0,owner addr]⟩
private def sym (kind : UInt8) (index : UInt16) (addr : UInt64) : Symbol :=
  ⟨0,kind,0,index,addr,0⟩
example (h : ElfHeader) : RelocateSymbols.value (file h 100) (file h 1000) none (sym 3 1 100) = 1000 := by simp +decide [RelocateSymbols.value, file, sym, owner]
example (h : ElfHeader) : RelocateSymbols.value (file h 100) (file h 1000) none (sym 1 1 108) = 1008 := by simp +decide [RelocateSymbols.value, file, sym, owner]
example (h : ElfHeader) : RelocateSymbols.value (file h 100) (file h 1000) none (sym 1 1 200) = 200 := by simp +decide [RelocateSymbols.value, file, sym, owner]
example (h : ElfHeader) : RelocateSymbols.value (file h 100) (file h 1000) none (sym 6 1 108) = 108 := by simp +decide [RelocateSymbols.value, sym]
example (h : ElfHeader) : RelocateSymbols.value (file h 100) (file h 1000) none (sym 3 0 100) = 100 := by simp +decide [RelocateSymbols.value, sym]
example (h : ElfHeader) : RelocateSymbols.value (file h 100) (file h 1000) none (sym 1 0xfff1 100) = 100 := by simp +decide [RelocateSymbols.value, sym]
