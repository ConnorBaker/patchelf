import CommonBucket
import Patchelf.Elf.Schemas
import Patchelf.Elf.ByteLevel

namespace CallableLookup.CommonBucket
open Patchelf.Elf

def header : ByteArray := ((table 0).write).extract 0 28

theorem header_fields : header.size = 28 ∧
    Reader.readU32 header 0 = 1 ∧ Reader.readU32 header 4 = 1 ∧
    Reader.readU32 header 8 = 1 ∧ Reader.readU32 header 12 = 6 ∧
    Reader.readU64 header 16 = 0xffffffffffffffff ∧ Reader.readU32 header 24 = 1 := by decide

theorem encode (word : UInt32) :
    (table word).write = header ++ Writer.writeU32 word := by rfl

theorem read_terminal (word : UInt32) :
    Reader.readU32 (table word).write 28 = word := by
  rw [encode]
  change Reader.readU32 (header ++ Writer.writeU32 word) (header.size + 0) = word
  rw [readU32_append_right, readU32_writeU32]
  simp

end CallableLookup.CommonBucket
