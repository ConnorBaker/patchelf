import Patchelf.Elf.FileTrailer
import Patchelf.Elf.ByteRoundtrip
open Patchelf.Elf Patchelf.Elf.Encoder
namespace FixedOrigin
open FileTrailer
def plannedOwnership (elf : ElfFile) : Ownership := Id.run do
  let h := elf.header
  let mut rs := addRange #[] 0 h.ehsize.toNat
  rs := addRange rs h.phoff.val (h.phnum.toNat * h.phentsize.toNat)
  rs := addRange rs h.shoff.val (h.shnum.toNat * h.shentsize.toNat)
  for sh in elf.sections.map toShdr do
    if sh.type != Layout.ShType.SHT_NULL && sh.type != Layout.ShType.SHT_NOBITS then
      rs := addRange rs sh.offset.val sh.size.val
  let recordsEnd := rs.foldl (fun x r => max x r.stop) 0
  for ph in elf.phdrs do
    if ph.type != Layout.PhType.PT_NULL then rs := addRange rs ph.offset.val ph.filesz.val
  return ⟨rs, recordsEnd, rs.foldl (fun x r => max x r.stop) recordsEnd⟩

theorem reopenOwnership (valid : t.IsValid) (pre : EncodePreconditions t) :
    parse (encodeBody t) = .ok ⟨t,valid⟩ ∧ ownership (encodeBody t) t = plannedOwnership t := by
  have canonical : encode t = encodeBody t := by
    simp only [encode_eq,pre.syncOk,prepLayoutForEncode_of_layoutAlreadyValid pre.layoutOk]
  rw [←canonical]
  refine ⟨parse_encode_roundtrip ⟨t,valid⟩ pre,?_⟩
  unfold ownership plannedOwnership
  simp only [shdrs_decode_encode t pre.syncOk pre.layoutOk pre.spliceDisjoint valid pre.sizeFit pre.shdrFit]
end FixedOrigin
#print axioms FixedOrigin.reopenOwnership
