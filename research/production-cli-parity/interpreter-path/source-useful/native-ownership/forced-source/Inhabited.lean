import OrigDomain
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
private def sourceRanges : Array FileTrailer.Interval :=
  #[⟨0,64⟩,⟨64,232⟩,⟨320,512⟩,⟨288,292⟩,⟨296,315⟩,⟨288,292⟩,⟨0,512⟩,⟨291,292⟩]
set_option cbv.warning false in
private theorem sorted : sourceRanges.qsort (fun a b => a.start < b.start) =
  #[⟨0,512⟩,⟨0,64⟩,⟨64,232⟩,⟨288,292⟩,⟨288,292⟩,⟨291,292⟩,⟨296,315⟩,⟨320,512⟩] := by
  cbv

private def rows := original.sections.map fun s =>
  ({name := s.name, type := s.type, flags := s.flags, addr := s.addr,
    offset := s.offset, size := ⟨s.shdrSize⟩, link := s.link, info := s.info,
    addralign := s.addralign, entsize := s.entsize} : SectionHeader)

private theorem getOwnership (b : ByteArray)
    (h : Decode.decodeShdrs b original.header.shoff.val original.header.shnum.toNat = rows) :
    FileTrailer.ownership b original =
     ⟨#[⟨0,64⟩,⟨64,232⟩,⟨320,512⟩,⟨288,292⟩,⟨296,315⟩,⟨288,292⟩,⟨0,512⟩,⟨291,292⟩],512,512⟩ := by
  simp only [FileTrailer.ownership,h]
  with_unfolding_all rfl

private theorem getSplit (b : ByteArray) (size : b.size = 512)
    (h : Decode.decodeShdrs b original.header.shoff.val original.header.shnum.toNat = rows) :
    FileTrailer.split b original = ⟨b,#[]⟩ := by
  unfold FileTrailer.split
  rw [getOwnership b h]
  simp only [size]
  rw [show (#[⟨0,64⟩,⟨64,232⟩,⟨320,512⟩,⟨288,292⟩,⟨296,315⟩,⟨288,292⟩,⟨0,512⟩,⟨291,292⟩] : Array FileTrailer.Interval) = sourceRanges from rfl, sorted]
  with_unfolding_all rfl

theorem canonicalDomain : Domain canonical := by
  have split := getSplit canonical originalSize
    (decodeRoundtripWitness_of_preconditions original parsed.isValid originReady).shdrs_decode
  exact ⟨parse_encode_roundtrip parsed originReady,originalSize,congrArg FileTrailer.Input.body split,
    by rw [split]; rfl,originalOctet,allOwners canonical,conflictingAt canonical originalSize originalOctet⟩

#print axioms canonicalDomain
end Patchelf.Research.TinyInterpreter
