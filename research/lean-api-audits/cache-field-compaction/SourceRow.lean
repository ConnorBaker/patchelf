import Direct
open Patchelf.Elf Patchelf.Elf.Reader Patchelf.Elf.Writer Patchelf.Elf.Encoder
namespace Patchelf.Elf.ResolutionCache

def sourceField (e : ElfFile) (src : ByteArray) (note i : Nat) : Prop :=
  let p := e.header.shoff.val
  let r := src.extract (p+i*64) (p+(i+1)*64)
  let start := p+(if i<note then i else i-1)*64
  let cell : ClassView.Span := ⟨start+44,4⟩
  i < e.sections.size ∧ i ≠ note ∧ p+(i+1)*64 ≤ src.size ∧
    readU64 r 8 &&& 0x40 != 0 ∧ readU32 r 4 ≠ 4 ∧ readU32 r 4 ≠ 9 ∧
    note < (readU32 r 44).toNat ∧ (readU32 r 44).toNat < e.sections.size ∧
    infoReads e cell true = [] ∧
    StoredNeeded.Licensed src [(cell,writeU32 (readU32 r 44-1))] (infoReads e cell false)

instance (e src n i) : Decidable (sourceField e src n i) := by unfold sourceField; infer_instance

theorem sourceField_read (e : ElfFile) (src : ByteArray) (note i : Nat)
    (h : sourceField e src note i) :
    let p := e.header.shoff.val
    let row := src.extract (p+i*64) (p+(i+1)*64)
    let start := p+(if i<note then i else i-1)*64
    ∃ bytes, compactRow e src row note start = .ok (true,bytes) ∧
      ∀ buf : ByteArray, start+64 ≤ buf.size →
        readU32 (splice buf start bytes) (start+44) = readU32 row 44-1 := by
  obtain ⟨_,_,bound,flag,k4,k9,above,within,disjoint,source⟩ := h
  apply rowRead _ _ _ _ _ _ flag k4 k9 above within _ disjoint source
  · simp [ByteArray.size_extract]
    omega
  · intro zero
    rw [zero] at above
    exact Nat.not_lt_zero _ above
#print axioms sourceField_read
end Patchelf.Elf.ResolutionCache
