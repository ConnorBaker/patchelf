import Patchelf.Elf.RuntimePathStop
import Patchelf.Elf.Splice

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace RetagQuery

/-- Run the actual path-removal header query on the emitted file, including its own size. -/
theorem header_after {src : ByteArray} {ws : Words} {h : StoredRunpath.Header} {ss : List Span}
    (source : (RuntimePathStop.header src.size).run src = .ok (h,ss))
    (license : Licensed src ws ss) :
    (RuntimePathStop.header (emit src ws).size).run (emit src ws) = .ok (h,ss) := by
  rw [emit_size]
  exact (RuntimePathStop.header src.size).replay source (fun _ hs => emit_read license hs)

/-- The single licensed copy is the same splice performed by the ordinary forced retag. -/
theorem header_after_splice {src bytes : ByteArray} {s : Span} {h : StoredRunpath.Header}
    {ss : List Span} (source : (RuntimePathStop.header src.size).run src = .ok (h,ss))
    (license : Licensed src [(s,bytes)] ss) :
    let out := Encoder.splice src s.pos bytes
    (RuntimePathStop.header out.size).run out = .ok (h,ss) := by
  obtain ⟨fit,len,_⟩ := license.1 (s,bytes) (by simp)
  change s.pos + s.len ≤ src.size at fit
  change s.len = bytes.size at len
  have small : bytes.size ≤ src.size-s.pos := by omega
  simpa [Encoder.splice, show s.pos+bytes.size ≤ src.size by omega, emit, oneCopy, Nat.min_eq_left small]
    using header_after source license

end RetagQuery
#print axioms RetagQuery.header_after_splice
