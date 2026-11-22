import Patchelf.Elf.StoredNeeded
open Patchelf.Elf

private theorem lane {pool : StringTable} (h : pool.lookup i = some name) (hj : j < name.size) :
    pool.bytes[i+j]? = name[j]? := by
  have eq := (StringTable.lookup_window h).2
  have k : j < (pool.bytes.extract i (i+name.size)).size := eq.symm ▸ hj
  have bytes := ByteArray.getElem_extract k
  have hbig := ByteArray.getElem_extract_aux k
  simp only [getElem?_pos pool.bytes (i+j) hbig, getElem?_pos name j hj]
  congr 1
  rw [← bytes]
  simp [eq]

/-- An index shared by two retained reads must give the same byte in both. -/
theorem samePoolLane {pool : StringTable} (a : pool.lookup i = some left)
    (b : pool.lookup k = some right) (hl : j < left.size) (hr : m < right.size)
    (pos : i+j = k+m) : left[j]? = right[m]? :=
  (lane a hl).symm.trans (pos ▸ lane b hr)

theorem suffixConflict (pool : StringTable) :
    ¬ (pool.lookup 29 = some "/original/long".toUTF8 ∧ pool.lookup 31 = some "x".toUTF8) := by
  rintro ⟨a,b⟩
  have ne : "/original/long".toUTF8[2]? ≠ "x".toUTF8[0]? := by decide
  exact ne (samePoolLane a b (j := 2) (m := 0) (by decide) (by decide) rfl)
