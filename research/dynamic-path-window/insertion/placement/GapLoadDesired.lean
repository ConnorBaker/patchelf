import GapInsertionSuccess
namespace ElfDenotation.GapLoadDesired
open Growth Growth.FormatSpec NameOnly.RuntimeCore

private def word (n : Nat) : Word .elf64 := ⟨n % 256^8,Nat.mod_lt _ (by decide)⟩
private theorem word_val (fits : n < 256^8) : (word n).val = n := Nat.mod_eq_of_lt fits

/-- A per-source-occurrence field carrier for the LOAD query mask, not a second PHT list. -/
def loadDesired (rw rx : Program) (wi ri backing poolSize : Nat) (item : Program × Nat) : Program :=
  if item.1.kind.val = 1 then
    if item.2 = wi then
      {item.1 with address := word (rw.address.val-backing), offset := word (rw.offset.val-backing), fileSize := word (rw.fileSize.val+backing), memorySize := word (rw.memorySize.val+backing)}
    else if item.2 = ri then
      {item.1 with fileSize := word (rx.fileSize.val+poolSize), memorySize := word (rx.fileSize.val+poolSize)}
    else item.1
  else item.1

theorem loadDesired_kind : (loadDesired rw rx wi ri backing poolSize item).kind = item.1.kind := by
  unfold loadDesired
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem loadDesired_mapping_fields (load : item.1.kind.val = 1)
    (rwSize : rw.fileSize.val+backing < 256^8)
    (rxSize : rx.fileSize.val+poolSize < 256^8) :
    (loadDesired rw rx wi ri backing poolSize item).address.val =
      (if item.2 = wi then rw.address.val-backing else item.1.address.val) ∧
    (loadDesired rw rx wi ri backing poolSize item).offset.val =
      (if item.2 = wi then rw.offset.val-backing else item.1.offset.val) ∧
    (loadDesired rw rx wi ri backing poolSize item).fileSize.val =
      (if item.2 = wi then rw.fileSize.val+backing else
        if item.2 = ri then rx.fileSize.val+poolSize else item.1.fileSize.val) := by
  have addressFit : rw.address.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le _ _) rw.address.isLt
  have offsetFit : rw.offset.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le _ _) rw.offset.isLt
  by_cases atRW : item.2 = wi
  · simp [loadDesired,load,atRW,word_val,rwSize,addressFit,offsetFit]
  · by_cases atRX : item.2 = ri
    · have distinct : ri ≠ wi := fun same => atRW (atRX.trans same)
      simp [loadDesired,load,atRX,distinct,word_val,rxSize]
    · simp [loadDesired,load,atRW,atRX]

theorem loadDesired_memory_field (load : item.1.kind.val = 1)
    (rwSize : rw.memorySize.val+backing < 256^8)
    (rxSize : rx.fileSize.val+poolSize < 256^8) :
    (loadDesired rw rx wi ri backing poolSize item).memorySize.val =
      (if item.2 = wi then rw.memorySize.val+backing else
        if item.2 = ri then rx.fileSize.val+poolSize else item.1.memorySize.val) := by
  by_cases atRW : item.2 = wi
  · simp [loadDesired,load,atRW,word_val,rwSize]
  · by_cases atRX : item.2 = ri
    · have distinct : ri ≠ wi := fun same => atRW (atRX.trans same)
      simp [loadDesired,load,atRX,distinct,word_val,rxSize]
    · simp [loadDesired,load,atRW,atRX]

end ElfDenotation.GapLoadDesired
