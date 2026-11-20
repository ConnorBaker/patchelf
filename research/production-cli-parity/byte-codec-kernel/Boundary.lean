import Patchelf.Elf.ByteLevel
open Patchelf.Elf.Reader Patchelf.Elf.Writer

-- An offset of one reads the high byte; the missing high byte defaults to zero.
example : readU16 (writeU16 0x1234) 1 = 0x12 := by decide +kernel
example : readU16 (writeU16 0x1234) 0 ≠ 0x3412 := by decide +kernel
example : readU32 (writeU32 0x01234567) 2 = 0x0123 := by decide +kernel
example : readU64 (writeU64 0xfedcba9876543210) 3 = 0xfedcba9876 := by decide +kernel
example : readU64 (writeU64 0xfedcba9876543210) 8 = 0 := by decide +kernel
