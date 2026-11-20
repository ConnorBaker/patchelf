import GapChoice
import PreparedByte
open Patchelf.Elf Patchelf.CLI Encoder FileTrailer
namespace FixedOrigin
local instance : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq

private theorem unequal (a b : ByteArray) (r : Interval) (k : Nat)
    (af : r.stop ≤ a.size) (bf : r.stop ≤ b.size) (low : r.start ≤ k) (high : k < r.stop)
    (diff : Reader.readU8 a k ≠ Reader.readU8 b k) :
    a.extract r.start r.stop ≠ b.extract r.start r.stop := by
  intro eq
  have ruler : r.start + (r.stop-r.start) = r.stop := by omega
  have same := (ByteArray.extract_eq_extract_iff_getElem (as:=a) (bs:=b) (i:=r.start) (j:=r.start)
    (len:=r.stop-r.start) (by omega) (by omega)).1 (by simpa only [ruler] using eq) (k-r.start) (by omega)
  apply diff
  have add : r.start + (k-r.start) = k := by omega
  simpa [Reader.readU8,show k < a.size by omega,show k < b.size by omega,add] using same

set_option linter.unusedSimpArgs false in
private theorem displaced (ordered : r.start ≤ r.stop) (body : input.body = src) (ne : raw ≠ src) (parsed : parse raw = .ok target)
    (bounded : (ownership raw target.elf).stop ≤ raw.size)
    (holes : input.holes.filter (hasData src) = #[r])
    (hit : (ownership raw target.elf).ranges.any (fun s => r.start < s.stop && s.start < r.stop) = true) :
    restore src old input raw = .ok (raw ++ src.extract r.start r.stop) := by
  have changed : (raw == src) = false := by simp [ne]
  unfold restore
  simp only [body,changed,↓reduceIte,bind,pure,Except.bind,Except.pure,holes,
    show (#[r] : Array Interval).isEmpty = false from rfl,
    Bool.false_and,Bool.false_eq_true,parsed,Except.mapError,
    show ¬ (ownership raw target.elf).stop > raw.size from by omega,↓reduceIte,
    List.forIn_toArray,List.forIn_cons,hit,Bool.not_true,Bool.false_and]
  simp [bind,pure,Except.bind,Except.pure,List.forIn_toArray,List.forIn_cons,
    ByteArray.copySlice_eq_append,Nat.add_sub_of_le ordered]

  rw [show raw.size + (min r.stop src.size-r.start) = (raw ++ src.extract r.start r.stop).size by simp [ByteArray.size_extract]]
  exact ByteArray.extract_zero_size
structure Collision (src : ByteArray) (e t : ElfFile) (r : Interval) (k : Nat) where
  model : OwnedModel t
  body : (split src e).body = src
  single : gaps src e = #[r]
  fits : r.stop ≤ src.size ∧ r.stop ≤ encodedFileSize t
  inside : r.start ≤ k ∧ k < r.stop
  bounded : (plannedOwnership t).stop ≤ encodedFileSize t
  hit : (plannedOwnership t).ranges.any (fun s => r.start < s.stop && s.start < r.stop) = true
  changed : Reader.readU8 src k ≠ Payload.plannedByte t k

theorem Collision.refutes (q : Collision src e t r k) : ¬ ChoiceMeaning src e ps (encodeBody t) := by
  let raw := encodeBody t
  have bound : r.stop ≤ raw.size := by simpa only [raw,encodeBody_size_eq] using q.fits.2
  have inside := q.inside
  have b := q.fits.2
  have diff : Reader.readU8 src k ≠ Reader.readU8 raw k := by
    simpa only [raw, Payload.plannedByte_eq t k (by omega)] using q.changed
  have ne : raw ≠ src := by intro he; exact diff (congrArg (Reader.readU8 · k) he.symm)
  have rd := q.model.reopen
  have restored := displaced (old:=e) (by omega : r.start ≤ r.stop) q.body ne rd.1
    (by simpa only [raw,rd.2,encodeBody_size_eq] using q.bounded) q.single (by simpa only [raw,rd.2] using q.hit)
  rintro ⟨out,p,h,_,_,holds⟩
  have target := (Except.ok.inj (h.symm.trans restored))
  have eq := (holds r (by simp [q.single])).2
  rw [target,ByteArray.extract_append, Nat.sub_eq_zero_of_le bound,show (src.extract r.start r.stop).extract (r.start-raw.size) 0 = ByteArray.empty by apply ByteArray.extract_eq_empty_iff.mpr; simp, ByteArray.append_empty] at eq
  exact unequal src raw r k q.fits.1 bound inside.1 inside.2 diff eq.symm

end FixedOrigin
