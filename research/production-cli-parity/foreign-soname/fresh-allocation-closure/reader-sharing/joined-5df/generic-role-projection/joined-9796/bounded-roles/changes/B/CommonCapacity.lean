import HeaderGeometry
import OneScan
import Patchelf.Elf.StoredRunpathRemoval

namespace Patchelf.Elf.ClassView.StoredRunpath

def Header.runtimeRow (h : Header) (src : ByteArray) (i : Nat) : Row :=
  let f := h.v.format
  let pos := h.runtime.pos + i * f.dynamic.size
  (scalarAt f src (f.dynamic.locate .tag pos), scalarAt f src (f.dynamic.locate .value pos))

theorem Header.rows_iff_scans (root : (header size).run source = .ok (h,ss)) :
    h.rows bytes = .ok rs ↔
      active (h.runtimeRow bytes) 0 (h.runtime.len / h.v.format.dynamic.size) = .ok rs ∧
      active (h.row bytes) 0 (h.dyn.file.len / h.v.format.dynamic.size) = .ok rs := by
  have origin := (header_geometry_origin root).2.2.2.2
  have same : h.runtimeRow bytes = h.row bytes := by
    funext i
    simp only [Header.runtimeRow,Header.row,Header.field,origin]
  rw [same]
  exact active_min_ok_iff

theorem read_scans (reading : read src = .ok (r,ss)) :
    active (r.head.runtimeRow src) 0 (r.head.runtime.len / r.head.v.format.dynamic.size) = .ok r.rows ∧
    active (r.head.row src) 0 (r.head.dyn.file.len / r.head.v.format.dynamic.size) = .ok r.rows ∧
    r.head.symbol src.size r.rows = .ok r.sym ∧
    names r.head.v.format (r.sym.file.bytes src) ((r.head.commonPool r.rows).bytes src) = .ok r.names := by
  obtain ⟨root,rows,sym,ns⟩ := read_parts reading
  obtain ⟨runtime,linked⟩ := (Header.rows_iff_scans root).mp rows
  exact ⟨runtime,linked,sym,ns⟩

#print axioms read_scans
end Patchelf.Elf.ClassView.StoredRunpath
