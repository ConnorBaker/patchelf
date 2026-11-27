import ElfTheory.NeededRead

namespace SliceName
open ElfTheory Editor.Header

def digits (i : Nat) : Nat → List UInt8
  | 0 => []
  | n+1 => i.toUInt8 :: digits (i/256) n

private theorem digits_iff (file : Nat → UInt8) (pos w i : Nat) (fits : i < 256^w) :
    (List.range' pos w).map file = digits i w ↔ Word.valueAt file pos w = i := by
  induction w generalizing pos i with
  | zero => simp [digits,Word.valueAt] at *; omega
  | succ w ih =>
    have small : i/256 < 256^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using fits)
    simp only [List.range'_succ,List.map_cons,digits,List.cons.injEq,ih (pos+1) _ small,Word.valueAt]
    have bound := (file pos).toNat_lt
    rw [← UInt8.toNat_inj]
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega

private theorem areaList (src : ByteArray) (p n : Nat) (fit : p+n ≤ src.size) :
    ((List.range' p n).map (fun i => src[i]?.getD 0)).toByteArray = src.extract p (p+n) := by
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_extract,Nat.min_eq_left fit]
  · intro i hi _
    have ok : p+i < src.size := by simp at hi; omega
    simp [ByteArray.getElem_eq_getElem_data,ByteArray.data_extract,ok]

theorem word_slice (src : ByteArray) (p n i : Nat) (fit : p+n ≤ src.size) (small : i < 256^n) :
    Word.readAt src p n = some i ↔ src.extract p (p+n) = (digits i n).toByteArray := by
  rw [←areaList src p n fit]
  simpa [Word.readAt,fit, ByteArray.ext_iff,← Array.toList_inj] using (digits_iff (fun j => src[j]?.getD 0) p n i small).symm

theorem name_slice (src name : ByteArray) (p : Area) (i : Nat) :
    Indirect.spelling (p.bytes src) i = some name ↔ 0 ∉ name.data ∧ i+name.size < p.len ∧
      src.extract (p.pos+i) (p.pos+i+(name.size+1)) = name.push 0 := by
  have h : Indirect.spelling (p.bytes src) i = some name ↔ Editor.StringPool.lookup (p.bytes src) i = .ok name := by
    unfold Indirect.spelling
    cases Editor.StringPool.lookup (p.bytes src) i <;> simp [Except.toOption]
  rw [h]
  have subread (room : i + name.size < p.len) :
      (p.bytes src).extract i (i+(name.size+1)) = src.extract (p.pos+i) (p.pos+i+(name.size+1)) := by
    simp only [Area.bytes,Area.stop,ByteArray.extract_extract,Nat.add_assoc]
    rw [Nat.min_eq_left (by omega)]
  constructor
  · intro good
    obtain ⟨size,wire⟩ := Editor.StringPool.lookup_wire good
    have room : i+name.size < p.len := by simp [Area.bytes,Area.stop,ByteArray.size_extract] at size; omega
    exact ⟨(Editor.StringPool.lookup_iff_wire.mp good).1,room,(subread room).symm.trans wire⟩
  · rintro ⟨clean,room,wire⟩
    exact Editor.StringPool.lookup_iff_wire.mpr ⟨clean,(subread room).trans wire⟩

theorem indexed (src name : ByteArray) (r : NeededRead.Ref) (bound : r.word.stop ≤ src.size) :
    r.name src = some name ↔ ∃ i < 256^r.word.len, 0 ∉ name.data ∧ i+name.size < r.pool.len ∧
      r.word.bytes src = (digits i r.word.len).toByteArray ∧
      src.extract (r.pool.pos+i) (r.pool.pos+i+(name.size+1)) = name.push 0 := by
  unfold NeededRead.Ref.name NeededRead.indexedName
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨i,word,spelled⟩
    have small : i < 256^r.word.len := by
      simp only [Word.readAt,show r.word.pos+r.word.len ≤ src.size from bound, ↓reduceIte,Option.some.injEq] at word
      exact word ▸ Word.valueAt_lt .. 
    obtain ⟨clean,room,spelled⟩ := (name_slice ..).mp spelled
    exact ⟨i,small,clean,room,(word_slice src _ _ i bound small).mp word,spelled⟩
  · rintro ⟨i,small,clean,room,word,spelled⟩
    exact ⟨i,(word_slice src _ _ i bound small).mpr word,(name_slice ..).mpr ⟨clean,room,spelled⟩⟩

end SliceName
