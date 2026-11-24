import LockedIndex
import Editor.Section
open Editor Header

/-- When the named reader succeeds, the index and terminator fit both the section and file. -/
theorem LockedIndex.namedBound {file path : ByteArray} {i : Nat}
    (read : (do let s ← Section.namedEntry file ".dynstr".toUTF8
                StringPool.lookup (s.file.bytes file) i) = .ok path) :
    ∃ s, Section.namedEntry file ".dynstr".toUTF8 = .ok s ∧ i + path.size + 1 ≤ s.file.len ∧
      s.file.pos + (i + path.size + 1) ≤ file.size := by
  cases found : Section.namedEntry file ".dynstr".toUTF8 with
  | error e => rw [found] at read; contradiction
  | ok s =>
    have room := lowerBound (by simpa only [found,bind,Except.bind] using read :
      StringPool.lookup (s.file.bytes file) i = .ok path)
    simp only [Area.bytes,Area.stop,ByteArray.size_extract] at room
    exact ⟨_,rfl,by omega,by omega⟩
