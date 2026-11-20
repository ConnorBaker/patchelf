import CommonSupport
import StockBound
import Patchelf.Elf.StoredRunpathRemoval

namespace Patchelf.Elf.ClassView.StoredRunpath

theorem exact_election (selected : uniqueIndex sections (fun (s : Section) =>
    s.kind == 6 && s.addr == addr && s.file == table) "linked DYNAMIC" = .ok i) :
    (match uniqueIndex sections (fun s => s.kind == 6 && s.addr == addr && s.file == table)
        "linked DYNAMIC" with
     | .ok j => Except.ok (ε := String) j
     | .error _ => uniqueIndex sections
         (fun s => s.kind == 6 && s.addr == addr && s.file.pos == table.pos) "linked DYNAMIC") = .ok i := by
  rw [selected]

theorem exact_spans (h : Header) (dyn : h.dyn.file = h.runtime)
    (extent : uniqueValue rows 10 = .ok n)
    (strings : h.v.backingWith size h.program addr n = .ok h.pool.file) :
    h.rows src = active (h.row src) 0 (h.dyn.file.len/h.v.format.dynamic.size) ∧
    h.commonPool rows = h.pool.file ∧ h.pool.file.pos + h.pool.file.len ≤ size := by
  refine ⟨by simp [Header.rows,Header.capacity,←dyn],?_,backing_extent strings⟩
  have len := CommonPool.backing_len strings
  simp [Header.commonPool,extent,←len,Except.toOption]

theorem exact_dynamic_extent {v : View} (run : v.backingWith size p va n = .ok span) (exactFile : dyn = span)
    (aligned : span.len % stride = 0) :
    (dyn.len % stride == 0 && dyn.pos + dyn.len ≤ size) = true := by
  subst dyn
  simp [aligned,backing_extent run]

#print axioms exact_spans
end Patchelf.Elf.ClassView.StoredRunpath
