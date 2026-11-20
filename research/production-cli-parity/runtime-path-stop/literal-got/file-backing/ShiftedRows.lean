import Patchelf.Elf.ClassDynamicReadback

namespace Patchelf.Research.ShiftedRows
open Patchelf.Elf ClassView StoredNeeded

private theorem read4 (f : Format) (x0 x1 x2 x3 : UInt8) :
    let b : ByteArray := ⟨#[x0,x1,x2,x3]⟩
    f.read b 0 4 = index f b := by
  cases f with | mk wide msb =>
    cases msb <;> simp [Format.read,Format.digit,index,digits,unword,
      Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ]
    · change (((x3.toNat*256+x2.toNat)*256+x1.toNat)*256+x0.toNat) = (x0.toNat+256*(x1.toNat+256*(x2.toNat+256*x3.toNat)))
      omega
    · change (((x0.toNat*256+x1.toNat)*256+x2.toNat)*256+x3.toNat) = (x3.toNat+256*(x2.toNat+256*(x1.toNat+256*x0.toNat)))
      omega

private theorem read8 (f : Format) (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) :
    let b : ByteArray := ⟨#[x0,x1,x2,x3,x4,x5,x6,x7]⟩
    f.read b 0 8 = index f b := by
  cases f with | mk wide msb =>
    cases msb <;> simp [Format.read,Format.digit,index,digits,unword,
      Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ]
    · change (((((((x7.toNat*256+x6.toNat)*256+x5.toNat)*256+x4.toNat)*256+x3.toNat)*256+x2.toNat)*256+x1.toNat)*256+x0.toNat) = (x0.toNat+256*(x1.toNat+256*(x2.toNat+256*(x3.toNat+256*(x4.toNat+256*(x5.toNat+256*(x6.toNat+256*x7.toNat)))))))
      omega
    · change (((((((x0.toNat*256+x1.toNat)*256+x2.toNat)*256+x3.toNat)*256+x4.toNat)*256+x5.toNat)*256+x6.toNat)*256+x7.toNat) = (x7.toNat+256*(x6.toNat+256*(x5.toNat+256*(x4.toNat+256*(x3.toNat+256*(x2.toNat+256*(x1.toNat+256*x0.toNat)))))))
      omega

theorem read_word (f : Format) (v : Nat) (fit : v < 256^f.word) :
    f.read (encode f f.word v) 0 f.word = v := by
  cases f with | mk wide msb =>
    cases wide <;> cases msb
    · exact (read4 (Format.mk false false) _ _ _ _).trans (index_encode (f := (Format.mk false false)) fit)
    · exact (read4 (Format.mk false true) _ _ _ _).trans (index_encode (f := (Format.mk false true)) fit)
    · exact (read8 (Format.mk true false) _ _ _ _ _ _ _ _).trans (index_encode (f := (Format.mk true false)) fit)
    · exact (read8 (Format.mk true true) _ _ _ _ _ _ _ _).trans (index_encode (f := (Format.mk true true)) fit)

def location (f : Format) (area : Span) (i : Nat) (key : Slot) : Span :=
  f.dynamic.locate key (area.pos+i*f.dynamic.size)

theorem emitted_word (f : Format) (s : Span) (v : Nat) (width : s.len = f.word)
    (fit : v < 256^f.word) (lic : Licensed src ws frame)
    (member : (s,encode f s.len v) ∈ ws) :
    f.read (emit src ws) s.pos s.len = v := by
  have bounds := (lic.1 _ member).1
  have eq := emit_word lic member
  have atZero := s.read_bytes (emit src ws) (by simpa using bounds) f 0 s.len (by omega)
  rw [Nat.add_zero] at atZero
  rw [← atZero,eq,width,read_word f v fit]

private theorem field_read (f : Format) (area : Span) (i : Nat) (key : Slot)
    (valid : key = .tag ∨ key = .value) (v : Nat)
    (fit : v < 256^f.word) (lic : Licensed src ws frame)
    (member : (location f area i key,encode f (location f area i key).len v) ∈ ws) :
    f.field (emit src ws) f.dynamic (area.pos+i*f.dynamic.size) key = v :=
  emitted_word f _ v (by rcases valid with rfl | rfl <;> rfl) fit lic member

/-- Decoding the actual emitted table needs just the assigned live fields and
the first NULL tag. The value in that final row is unconstrained. -/
theorem rows (f : Format) (area : Span) (kept : List (Nat × Nat))
    (lic : Licensed src ws frame) (inside : area.within src.size)
    (whole : area.len%f.dynamic.size = 0) (room : kept.length < area.len/f.dynamic.size)
    (live : ∀ r ∈ kept, r.1 ≠ 0 ∧ r.1 < 256^f.word ∧ r.2 < 256^f.word)
    (members : ∀ i : Fin kept.length,
      (location f area i.val .tag,encode f (location f area i.val .tag).len kept[i.val].1) ∈ ws ∧
      (location f area i.val .value,encode f (location f area i.val .value).len kept[i.val].2) ∈ ws)
    (stop : (location f area kept.length .tag,encode f (location f area kept.length .tag).len 0) ∈ ws) :
    f.rows (emit src ws) area = .ok kept.toArray := by
  apply DynamicRows.decode_rows _ _ _ _ (by simpa using inside) whole (by simpa using room)
  · intro i
    let j : Fin kept.length := ⟨i.val,by simpa using i.isLt⟩
    obtain ⟨nz,kt,kv⟩ := live _ (List.getElem_mem j.isLt)
    obtain ⟨tk,vk⟩ := members j
    simpa [j] using And.intro nz (And.intro
      (field_read f area j.val .tag (Or.inl rfl) _ kt lic tk)
      (field_read f area j.val .value (Or.inr rfl) _ kv lic vk))
  · simpa using field_read f area kept.length .tag (Or.inl rfl) 0 (Nat.pow_pos (by decide)) lic stop

end Patchelf.Research.ShiftedRows
#print axioms Patchelf.Research.ShiftedRows.rows
