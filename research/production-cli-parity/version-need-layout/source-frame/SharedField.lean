import Patchelf.Elf.Adapter
namespace Patchelf.Research.NeedStable
open Elf
private def overlapped : ByteArray :=
  Writer.writeU16 1 ++ Writer.writeU16 1 ++ Writer.writeU32 1 ++
    Writer.writeU32 4 ++ Writer.writeU32 0 ++ Writer.writeU32 0
private def first := Decode.decodeVerneed overlapped 0
private def changed := Adapter.writeVerneedInto ⟨#[{first with vn_file := 2}]⟩ overlapped

-- The auxiliary starts four bytes after the header:
-- the same entire word supplies both the header filename and the auxiliary hash.
#guard first.vn_file == 1 && first.aux[0]?.map (·.vna_hash) == some 1
#guard changed == overlapped
#guard (Decode.decodeVerneed changed 0).vn_file == 1
end Patchelf.Research.NeedStable
