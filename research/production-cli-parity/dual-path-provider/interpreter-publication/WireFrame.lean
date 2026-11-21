import Patchelf.Elf.Validate
import Patchelf.Elf.StoredNeeded

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

namespace InterpreterWire

def headers (base count : Nat) : List Span :=
  (List.range count).map fun i => ⟨base+i*64,64⟩

theorem rows (src : ByteArray) (ws : Words) (base count : Nat)
    (fits : base+count*64≤src.size) (license : Licensed src ws (headers base count)) :
    Decode.decodeShdrs (emit src ws) base count = Decode.decodeShdrs src base count := by
  apply Array.ext (by simp only [Decode.decodeShdrs_size])
  intro i h _
  have hi : i<count := by simpa only [Decode.decodeShdrs_size] using h
  let pos := base+i*64
  have bound : pos+64≤src.size := by dsimp [pos]; omega
  have mem : (Span.mk pos 64) ∈ headers base count := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have eq := emit_read license mem
  rw [Decode.decodeShdrs_getElem,Decode.decodeShdrs_getElem]
  change Decode.decodeShdr (emit src ws) pos = Decode.decodeShdr src pos
  rw [decodeShdr_eq_slice _ _ (by simpa only [emit_size] using bound),decodeShdr_eq_slice src _ bound]
  exact congrArg (fun b => Decode.decodeShdr b 0) eq

theorem support (src : ByteArray) (ws : Words) (h : ElfHeader) (target : ElfFile)
    (base : target.header.shoff.val=h.shoff.val) (count : target.header.shnum.toNat=h.shnum.toNat)
    (fits : h.shoff.val+h.shnum.toNat*64≤src.size)
    (license : Licensed src ws (headers h.shoff.val h.shnum.toNat))
    (bounds : (Decode.decodeShdrs src h.shoff.val h.shnum.toNat).any (fun s =>
      s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
      s.size.val != 0 && src.size < s.offset.val+s.size.val) = false)
    (apart : declaredSectionsDisjoint (Decode.decodeShdrs src h.shoff.val h.shnum.toNat))
    (table : declaredTableDisjoint h (Decode.decodeShdrs src h.shoff.val h.shnum.toNat)) :
    validateImageSections (emit src ws) target true = validateElfFileWithSupport target (true,true) true := by
  unfold validateImageSections
  rw [base,count,rows src ws _ _ fits license]
  have freshTable : declaredTableDisjoint target.header (Decode.decodeShdrs src h.shoff.val h.shnum.toNat) := by
    simpa only [declaredTableDisjoint,base] using table
  simp only [emit_size,bounds,Bool.false_eq_true,if_false,decide_eq_true apart,decide_eq_true freshTable]

end InterpreterWire
#print axioms InterpreterWire.support
