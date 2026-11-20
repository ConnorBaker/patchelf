import Patchelf.Elf.ByteLevel
open Patchelf.Elf Patchelf.Elf.Reader Patchelf.Elf.Writer
#print axioms Patchelf.Elf.readU64_byte_7
#print axioms Patchelf.Elf.readU16_lane
#print axioms Patchelf.Elf.readU32_lane
#print axioms Patchelf.Elf.readU64_lane
#print axioms Patchelf.Elf.writeU16_readU16_extract
#print axioms Patchelf.Elf.writeU32_readU32_extract
#print axioms Patchelf.Elf.writeU64_readU64_extract
#eval show IO Unit from do
  let bytes := ByteArray.mk #[17,34,51,68,85,102,119,136,153]
  for off in [0,1,2,7,8,9,10] do
    let samples := [(2,writeU16 (readU16 bytes off)),(4,writeU32 (readU32 bytes off)),(8,writeU64 (readU64 bytes off))]
    for (n,out) in samples do
      let seen := bytes.extract off (off+n)
      let padded := ByteArray.mk (Array.ofFn (fun i : Fin n => readU8 bytes (off+i.val)))
      if out != padded || ((out == seen) != decide (off+n ≤ bytes.size)) then
        throw (IO.userError "partial and complete source windows were conflated")
      IO.println (off,n,out.data.toList,seen.data.toList)

private theorem complete_iff {source out : ByteArray} {off width : Nat} (size : out.size=width)
    (positive : 0<width) (complete : off+width ≤ source.size → out=source.extract off (off+width)) :
    out=source.extract off (off+width) ↔ off+width ≤ source.size := by
  refine ⟨fun eq => ?_, complete⟩
  have lengths := congrArg ByteArray.size eq
  rw [size,ByteArray.size_extract] at lengths
  omega

theorem exact16 (bs : ByteArray) (off : Nat) :
    writeU16 (readU16 bs off)=bs.extract off (off+2) ↔ off+2 ≤ bs.size :=
  complete_iff rfl (by decide) (writeU16_readU16_extract bs off)
theorem exact32 (bs : ByteArray) (off : Nat) :
    writeU32 (readU32 bs off)=bs.extract off (off+4) ↔ off+4 ≤ bs.size :=
  complete_iff rfl (by decide) (writeU32_readU32_extract bs off)
theorem exact64 (bs : ByteArray) (off : Nat) :
    writeU64 (readU64 bs off)=bs.extract off (off+8) ↔ off+8 ≤ bs.size :=
  complete_iff rfl (by decide) (writeU64_readU64_extract bs off)
#print axioms exact64
