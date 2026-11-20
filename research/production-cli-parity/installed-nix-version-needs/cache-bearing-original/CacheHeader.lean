import ProjectedImage
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded Projection

def projectedHeader (src : ByteArray) (ws : Words) : Option ElfHeader := do
  let bs := window src ws ⟨0,64⟩
  if n : 64 ≤ bs.size then
    let i := Decode.decodeIdent bs 0 (by omega)
    let h := Decode.decodeHeader bs 0 (by omega)
    if i.magicOk && i.classByte == Layout.ElfClass.elf64.encode && i.dataByte == Layout.ElfData.lsb.encode &&
       h.phoff.val+h.phnum.toNat*h.phentsize.toNat ≤ src.size &&
       h.shoff.val+h.shnum.toNat*h.shentsize.toNat ≤ src.size &&
       h.phentsize.toNat == Layout.phdrSize && h.shentsize.toNat == Layout.shdrSize &&
       h.shstrndx.toNat < h.shnum.toNat then return h
    none
  else none

theorem projected_header (valid : Licensed src ws []) (enough : 64 ≤ src.size)
    (ok : projectedHeader src ws = some h) :
    Parse.parseHeader (emit src ws) = .ok h := by
  let bs := window src ws ⟨0,64⟩
  have win : (emit src ws).extract 0 64 = bs := window_eq valid ⟨0,64⟩
  have hd : 0+64 ≤ (emit src ws).size := by simpa only [emit_size,Nat.zero_add] using enough
  have len : bs.size = 64 := by rw [← win]; simp [ByteArray.size_extract,emit_size,Nat.min_eq_left enough]
  have hb : 0+64 ≤ bs.size := by omega
  have b (k : Nat) (hk : k+1 ≤ 64) :
      Reader.readU8 (emit src ws) (0+k) = Reader.readU8 bs (0+k) := by
    rw [readU8_extract_eq _ 0 64 k hk hd,win,Nat.zero_add]
  have hdr : Decode.decodeHeader (emit src ws) 0 hd = Decode.decodeHeader bs 0 hb := by
    rw [decodeHeader_eq_slice, decodeHeader_eq_slice]
    congr 1
    change (emit src ws).extract 0 64 = bs.extract 0 64
    rw [win,← len,ByteArray.extract_zero_size]
  simp only [projectedHeader,← show bs=window src ws ⟨0,64⟩ from rfl,dif_pos (show 64 ≤ bs.size by omega)] at ok
  split at ok <;> try contradiction
  next yes =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨⟨⟨⟨hm,hc⟩,he⟩,hp⟩,hs⟩,ep⟩,es⟩,idx⟩ := yes
    have eq : Decode.decodeHeader bs 0 hb = h := Option.some.inj ok
    rw [← eq]
    simp only [Parse.parseHeader,Layout.ehdrSize,emit_size,Nat.not_lt_of_ge enough,dite_false,
      Decode.decodeIdent,b 0 (by decide),b 1 (by decide),b 2 (by decide),b 3 (by decide),
      b Layout.EI_CLASS (by decide),b Layout.EI_DATA (by decide),hdr]
    simp only [Decode.decodeIdent] at hm hc he
    rw [hm,hc,he]
    rw [ep] at hp
    rw [es] at hs
    simp [ep,es,Nat.not_lt_of_ge hp,Nat.not_lt_of_ge hs,Nat.not_le_of_gt idx]
end Patchelf.Elf.ResolutionCache.Phases
