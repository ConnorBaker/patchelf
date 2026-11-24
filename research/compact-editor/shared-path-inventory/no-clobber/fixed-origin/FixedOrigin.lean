import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate

open Editor Header Dynamic
open private scan_frame from Editor.DynamicPrefixProof
namespace FixedOrigin

private theorem extendScan (f : Format) (file : ByteArray) (pos n m : Nat) (rs : List WordRow)
    (fits : n ≤ m)
    (h : scanWords f (file.extract pos (pos+n*(2*f.width))) n 0 [] = .ok rs) :
    scanWords f (file.extract pos (pos+m*(2*f.width))) m 0 [] = .ok rs := by
  apply (by simpa using scan_frame f _ (file.extract pos (pos+m*(2*f.width))) n m 0 0 [] [] rs h fits)
  intro i hi
  have left := Nat.mul_le_mul_right (2*f.width) hi
  have right := Nat.mul_le_mul_right (2*f.width) (Nat.le_trans hi fits)
  simp only [cellAt,ByteArray.extract_extract,
    Nat.min_eq_left (Nat.add_le_add_left left pos),Nat.min_eq_left (Nat.add_le_add_left right pos)]

theorem sliceScan (f : Format) (file : ByteArray) (pos n : Nat)
    (fit : pos+n*(2*f.width) ≤ file.size) :
    wordsIn f (file.extract pos (pos+n*(2*f.width))) =
      scanWords f (file.extract pos (pos+n*(2*f.width))) n 0 [] := by
  apply words_of_scan; rw [ByteArray.size_extract,Nat.min_eq_left fit]; omega

theorem electedScan (out : ByteArray) (pos n : Nat) (s : Section.Site) (t : Section.Table) (f : Format)
    (fmt : format out = f) (site : prefixSite out = .ok (s,t)) (start : s.entry.file.pos = pos)
    (length : s.entry.file.len = n*(2*f.width)) (extent : s.entry.file.stop ≤ out.size) :
    prefixWords out = scanWords f (out.extract pos (pos+n*(2*f.width))) n 0 [] := by
  simpa only [prefixWords,site,bind,Except.bind,fmt,Area.bytes,Area.stop,start,length] using
    sliceScan f out pos n (by simpa [Area.stop,start,length] using extent)

/-- The original retained file slice owns a successful stopped reading. The
    re-elected table can have a different extent after the edit. -/
theorem retained (src out : ByteArray) (pos n m : Nat) (s : Section.Site) (t : Section.Table)
    (rs : List WordRow) (f : Format) (fmt : format out = f)
    (site : prefixSite out = .ok (s,t)) (start : s.entry.file.pos = pos)
    (length : s.entry.file.len = m*(2*f.width)) (extent : s.entry.file.stop ≤ out.size)
    (oldFit : pos + n*(2*f.width) ≤ src.size)
    (formatSrc : format src = f)
    (old : wordsIn (format src) (src.extract pos (pos+n*(2*f.width))) = .ok rs)
    (keep : out.extract pos (pos+n*(2*f.width)) = src.extract pos (pos+n*(2*f.width))) :
    (n ≤ m → prefixWords out = .ok rs) ∧
    (∀ got, prefixWords out = .ok got → got = rs) := by
  rw [formatSrc,sliceScan _ _ _ _ oldFit,← keep] at old
  rw [electedScan _ _ _ _ _ _ fmt site start length extent]
  refine ⟨fun h => extendScan f out pos n m rs h old,fun got h => ?_⟩
  rcases Nat.le_total n m with hle | hle
  · exact Except.ok.inj (h.symm.trans (extendScan f out pos n m rs hle old))
  · exact Except.ok.inj ((extendScan f out pos m n got hle h).symm.trans old)
end FixedOrigin
