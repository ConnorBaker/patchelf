module
public import Patchelf.CLI
public import Patchelf.Elf.ByteRoundtrip
import all Patchelf.Elf.ByteRoundtrip
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.CLI
namespace VersionSupport.MovedPool

/-- The two possible tables in the real editor's compact/shared placement choice. -/
def planned (page : Option Nat) (src : ByteArray) (before edited : ElfFile) (shared : Bool) : ElfFile :=
  let grown := (PoolGrowth.extend? before edited).getD edited
  let placed := (coverDynamicGrowth? src before grown).getD grown
  prepLayoutForEncodeWith page (syncDtStrszInFile placed) (lostMappings before placed)
    (fun target => syncDtAddrTagsInFile target (placedAddress before target)) shared

def sizeOwners (src : ByteArray) (e : ElfFile) (i : Nat) (a : Section) : List SizeReader :=
  e.phdrs.zipIdx.toList.flatMap fun (p,j) =>
    if p.type == Layout.PhType.PT_DYNAMIC && p.offset == a.offset && p.vaddr == a.addr then
      dynamicSizeReaders src e i j else []

open Layout Writer Encoder in
theorem section_window (e : ElfFile) (i : Nat) (hi : i < e.sections.size)
    (file : (e.sections[i]'hi).type ≠ ShType.SHT_NOBITS)
    (active : (e.sections[i]'hi).type ≠ ShType.SHT_NULL)
    (separate : ∀ j (hj : j < e.sections.size), i ≠ j →
      (e.sections[j]'hj).type = ShType.SHT_NOBITS ∨ (e.sections[j]'hj).type = ShType.SHT_NULL ∨
      IntervalDisjoint (e.sections[j]'hj).offset.val ((e.sections[j]'hj).offset.val+(e.sections[j]'hj).encodedSize)
        (e.sections[i]'hi).offset.val ((e.sections[i]'hi).offset.val+(e.sections[i]'hi).encodedSize)) :
    (encodeBody e).extract (e.sections[i]'hi).offset.val ((e.sections[i]'hi).offset.val + (e.sections[i]'hi).encodedSize)
      = (e.sections[i]'hi).writeContent := by
  apply extract_eq_of_readU8 _ _ _ _ (Section_writeContent_size_eq _)
  · rw [encodeBody_size_eq]
    exact section_end_le_encodedFileSize e i hi file active
  · intro k hk
    rw [encodeBody_eq]
    apply readU8_foldl_section_recovers _ _ i hi file active _ separate _ k hk
    · simpa only [splice_size,zeroBytes_size] using section_end_le_encodedFileSize e i hi file active
    · intro j hj
      by_cases nb : (e.sections[j]'hj).type = ShType.SHT_NOBITS
      · exact Or.inl nb
      by_cases nl : (e.sections[j]'hj).type = ShType.SHT_NULL
      · exact Or.inr (Or.inl nl)
      exact Or.inr (Or.inr (by simpa only [splice_size,zeroBytes_size] using section_end_le_encodedFileSize e j hj nb nl))
end VersionSupport.MovedPool
