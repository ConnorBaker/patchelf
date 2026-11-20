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

theorem placed_bytes (page : Option Nat) (src : ByteArray) (before edited : ElfFile) :
    ∃ shared, encodeEditWith page before edited (some src) = encodeBody (planned page src before edited shared) := by
  unfold encodeEditWith encodeWithTable planned
  dsimp only [Option.bind_some]
  split
  · exact ⟨false,rfl⟩
  · simp only [Id.run,bind,pure]
    split <;> first | exact ⟨false,rfl⟩ | (split <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩)

theorem run_dyn (opts : Options) (src : ByteArray) (before : ElfFile) (opName : String)
    (op : (v : ValidElfFile) → v.dynamic.isSome → ValidElfFile)
    (typed : Adapter.ofElfFile before = .ok v) (dynamic : v.dynamic = some dyn)
    (edited : ElfFile) (applied : Adapter.toElfFile before (op v (by simp [dynamic])) = edited)
    (oldIdx : before.dynamicIdx = some i) (oldSec : before.sections[i]? = some a)
    (newSec : edited.sections[i]? = some b) (size : b.encodedSize ≤ a.encodedSize) :
    runDynOp opts opName before op (some src) =
      .ok (.bytes (encodeEditWith opts.pageSize before edited (some src))) := by
  simp [runDynOp,typed,applied,retainsDynamicSizeBytes,oldIdx,oldSec,newSec,size]
  split <;> simp_all

def sizeOwners (src : ByteArray) (e : ElfFile) (i : Nat) (a : Section) : List SizeReader :=
  e.phdrs.zipIdx.toList.flatMap fun (p,j) =>
    if p.type == Layout.PhType.PT_DYNAMIC && p.offset == a.offset && p.vaddr == a.addr then
      dynamicSizeReaders src e i j else []

theorem run_dyn_unread (opts : Options) (src : ByteArray) (before : ElfFile) (opName : String)
    (op : (v : ValidElfFile) → v.dynamic.isSome → ValidElfFile)
    (typed : Adapter.ofElfFile before = .ok v) (dynamic : v.dynamic = some dyn)
    (edited : ElfFile) (applied : Adapter.toElfFile before (op v (by simp [dynamic])) = edited)
    (oldIdx : before.dynamicIdx = some i) (oldSec : before.sections[i]? = some a)
    (newSec : edited.sections[i]? = some b) (empty : (sizeOwners src before i a).isEmpty = true) :
    runDynOp opts opName before op (some src) =
      .ok (.bytes (encodeEditWith opts.pageSize before edited (some src))) := by
  dsimp [sizeOwners] at empty
  have kept (raw) : retainsDynamicSizeBytes src raw before edited = true := by
    simp only [retainsDynamicSizeBytes,oldIdx,oldSec,newSec]
    split <;> simp_all
  simp [runDynOp,typed,applied,kept]
  split <;> simp_all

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
