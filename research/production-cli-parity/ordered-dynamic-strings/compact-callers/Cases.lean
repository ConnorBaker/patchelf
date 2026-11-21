import Readback
namespace Patchelf.Research.CompactPair
open Elf CLI
private def check (tag : UInt64) (value : UInt64) : Bool := Id.run do
  let a : DynEntry := ⟨.rpath,7⟩
  let b : DynEntry := ⟨DynTag.decodeU64 tag,value⟩
  let src := a.write ++ b.write ++ (DynEntry.mk .null 0).write
  let dst := output src 0 b
  let rows := Decode.decodeDynamic dst 0 3
  return rows.size == 2 && ((rows[0]?).getD (DynEntry.mk .null 0)).write == (adjusted b).write &&
    ((rows[1]?).getD (DynEntry.mk .null 0)).write == (DynEntry.mk .null 0).write && dst.size == src.size
#eval check 1 7
#eval check 0x70000035 0x1234
#eval check 0x70000035 18446744073709551615
#eval (adjusted ⟨DynTag.decodeU64 0x70000035,0x1234⟩).value.toNat == 0x1244
#eval (adjusted ⟨DynTag.decodeU64 0x70000035,0x1234⟩).value.toNat != 0x1234
#print axioms source_readback
#print axioms needed_invalid_first
end Patchelf.Research.CompactPair
