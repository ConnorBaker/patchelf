import Patchelf.Elf.ParseHeader

namespace Patchelf.Elf.Parse

/-- A same-sized edit retains even the errors of the production ELF64 header reader
    when it retains the ELF header bytes. The parser also compares table extents to file size. -/
theorem header_frame {src dst : ByteArray} (size : dst.size = src.size)
    (window : dst.extract 0 64 = src.extract 0 64) : parseHeader dst = parseHeader src := by
  by_cases short : src.size < 64
  · simp only [parseHeader, Layout.ehdrSize, size, short, dite_true]
  have hs : 0 + 64 ≤ src.size := by omega
  have hd : 0 + 64 ≤ dst.size := by omega
  have byte (k : Nat) (bound : k + 1 ≤ 64) : Reader.readU8 dst (0+k) = Reader.readU8 src (0+k) := by
    rw [readU8_extract_eq dst 0 64 k bound hd, readU8_extract_eq src 0 64 k bound hs, window]
  have header : Decode.decodeHeader dst 0 hd = Decode.decodeHeader src 0 hs := by
    rw [decodeHeader_eq_slice, decodeHeader_eq_slice]
    congr 1
  simp only [parseHeader, Layout.ehdrSize, short, dite_false,
    Decode.decodeIdent, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide),
    byte Layout.EI_CLASS (by decide), byte Layout.EI_DATA (by decide), header, size]

end Patchelf.Elf.Parse
