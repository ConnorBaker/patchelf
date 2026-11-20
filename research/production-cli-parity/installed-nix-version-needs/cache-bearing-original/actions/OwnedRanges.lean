import PrefixParser
import RestoreWords
open Patchelf.Elf ClassView StoredNeeded FileTrailer
namespace Patchelf.Elf.ResolutionCache.Phases
def rangesAt (h : ElfHeader) (phs : Array ProgramHeader) (sections : Array SectionHeader) : Ownership := Id.run do
  let mut rs := addRange #[] 0 h.ehsize.toNat
  rs := addRange rs h.phoff.val (h.phnum.toNat * h.phentsize.toNat)
  rs := addRange rs h.shoff.val (h.shnum.toNat * h.shentsize.toNat)
  for sh in sections do
    if sh.type != Layout.ShType.SHT_NULL && sh.type != Layout.ShType.SHT_NOBITS then
      rs := addRange rs sh.offset.val sh.size.val
  let recordsEnd := rs.foldl (fun x r => max x r.stop) 0
  for ph in phs do
    if ph.type != Layout.PhType.PT_NULL then rs := addRange rs ph.offset.val ph.filesz.val
  return ⟨rs, recordsEnd, rs.foldl (fun x r => max x r.stop) recordsEnd⟩

theorem ranges_elected (b : ByteArray) (e : ElfFile) :
    ownership b e = rangesAt e.header e.phdrs (Decode.decodeShdrs b e.header.shoff.val e.header.shnum.toNat) := rfl

end Patchelf.Elf.ResolutionCache.Phases
