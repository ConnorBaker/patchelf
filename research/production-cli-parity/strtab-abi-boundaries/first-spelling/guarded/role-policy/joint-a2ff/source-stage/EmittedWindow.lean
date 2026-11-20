import FirstStage
import Patchelf.Elf.ByteRoundtrip
open Patchelf.Elf Patchelf.CLI
namespace FirstStage

/-- Candidate coordinates before emitting any bytes. The functions are the
    allocator and original-program-size adjustment used by encodeEditWith. -/
def placed (src : ByteArray) (e edited : ElfFile) : ElfFile :=
  let base := (PoolGrowth.extend? e edited).getD edited
  (coverDynamicGrowth? src e base).getD base

theorem direct_bytes (page : Option Nat) (src : ByteArray) (e edited : ElfFile)
    (mask : lostMappings e (placed src e edited) = none)
    (fits : layoutAlreadyValid (syncDtStrszInFile (placed src e edited)) = true) :
    encodeEditWith page e edited (some src) = encode (placed src e edited) := by
  let base := placed src e edited
  change encodeWithTable page base (lostMappings e base) _ = encode base
  change lostMappings e base = none at mask
  change layoutAlreadyValid (syncDtStrszInFile base) = true at fits
  rw [mask]
  simp [encodeWithTable, prepLayoutForEncodeWith, fits, encode_eq, prepLayoutForEncode]

theorem section_window (page : Option Nat) (src : ByteArray) (e edited : ElfFile) :
    let base := placed src e edited
    let t := syncDtStrszInFile base
    lostMappings e base = none → layoutAlreadyValid t = true →
    (∀ ds, base.dynstr = some ds → ds.bytes.size < UInt64.size) → t.spliceRegionsDisjoint →
    ∀ (i : Nat) (h : i < t.sections.size),
    let s := t.sections[i]'h
    s.type ≠ Layout.ShType.SHT_NOBITS → s.type ≠ Layout.ShType.SHT_NULL →
    (encodeEditWith page e edited (some src)).extract s.offset.val (s.offset.val+s.encodedSize) =
      s.writeContent := by
  intro base t mask fits width separate i h s backed active
  have stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent base width)
  rw [direct_bytes page src e edited mask fits]
  have normal : encode base = encode t := by
    simp [encode_eq, stable, t]
  rw [normal]
  exact extract_encode_eq_section_writeContent t stable fits separate i h backed active

end FirstStage
#print axioms FirstStage.section_window
