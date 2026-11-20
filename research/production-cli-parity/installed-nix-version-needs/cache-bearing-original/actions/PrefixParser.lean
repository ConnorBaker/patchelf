import CacheHeader
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases

theorem slice_prefix (big small : ByteArray) (n : Nat) (pre : small = big.extract 0 n)
    (fit : pos+len ≤ small.size) : big.extract pos (pos+len) = small.extract pos (pos+len) := by
  subst small
  simp only [ByteArray.extract_extract,Nat.zero_add]
  congr 1
  simp only [ByteArray.size_extract,Nat.sub_zero] at fit
  omega

attribute [local irreducible] Decode.decodeShdrs Decode.decodePhdrs decodeSectionContent in
theorem extend_image (small big : ByteArray) (n : Nat) (h : ElfHeader) (pe : ParsedElf)
    (pre : small=big.extract 0 n) (old : parse small=.ok pe)
    (smallH : Parse.parseHeader small=.ok h) (bigH : Parse.parseHeader big=.ok h)
    (p : h.phoff.val+h.phnum.toNat*56 ≤ small.size) (s : h.shoff.val+h.shnum.toNat*64 ≤ small.size)
    (owned : ∀ sh ∈ Decode.decodeShdrs small h.shoff.val h.shnum.toNat,
      sh.type ≠ Layout.ShType.SHT_NOBITS → sh.offset.val+sh.size.val ≤ small.size) :
    parse big=.ok pe := by
  have sizes : small.size ≤ big.size := by rw [pre];simp [ByteArray.size_extract]; omega
  have ph : Decode.decodePhdrs big h.phoff.val h.phnum.toNat = Decode.decodePhdrs small h.phoff.val h.phnum.toNat := by
    apply Array.ext
    · simp
    · intro i hi _
      have iLt : i<h.phnum.toNat := by simpa using hi
      rw [Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem,decodePhdr_eq_slice _ _ (by change _+56 ≤ _;omega),
        decodePhdr_eq_slice small _ (by change _+56 ≤ _;omega)]
      exact congrArg (fun b => Decode.decodePhdr b 0) (slice_prefix big small n pre (pos:=h.phoff.val+i*56) (len:=56) (by omega))
  have sh : Decode.decodeShdrs big h.shoff.val h.shnum.toNat = Decode.decodeShdrs small h.shoff.val h.shnum.toNat := by
    apply Array.ext
    · simp
    · intro i hi _
      have iLt : i<h.shnum.toNat := by simpa using hi
      rw [Decode.decodeShdrs_getElem,Decode.decodeShdrs_getElem,decodeShdr_eq_slice _ _ (by change _+64 ≤ _;omega),
        decodeShdr_eq_slice small _ (by change _+64 ≤ _;omega)]
      exact congrArg (fun b => Decode.decodeShdr b 0) (slice_prefix big small n pre (pos:=h.shoff.val+i*64) (len:=64) (by omega))
  have same : parseImage big = parseImage small := by
    unfold parseImage
    rw [smallH,bigH]
    simp only [bind,Except.bind,pure,Except.pure,ph,sectionsFromShdrs,sh]
    congr 2
    apply Array.map_congr_left
    intro row mem
    have bytes (nb : row.type ≠ Layout.ShType.SHT_NOBITS) :
        Reader.readBytes big row.offset.val row.size.val = Reader.readBytes small row.offset.val row.size.val :=
      slice_prefix big small n pre (owned row mem nb)
    have fixed := Research.ProductionInsertion.decodeSectionContent_frame big small row row rfl rfl bytes
    simp only [sectionFromShdr,fixed]
  unfold parse at old ⊢
  rw [same,old]

end Patchelf.Elf.ResolutionCache.Phases
