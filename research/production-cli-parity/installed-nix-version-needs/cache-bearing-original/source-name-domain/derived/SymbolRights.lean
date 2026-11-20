import CellCover
import SourceNameCells
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
namespace Patchelf.Research.ForceRole

/-- The selected name index remains zero in both roles or both refer to a common spelled name.
The index fields themselves may differ. Neither result is obtained by reading a proposed target name. -/
theorem symbols_of_cells (f : Format) (table pool : Span)
    (valid : Licensed src ws []) (tFit : table.pos+table.len≤src.size) (pFit : pool.pos+pool.len≤src.size)
    (each : ∀ k < table.len/f.symbol.size,
      let ofs := k*f.symbol.size
      let old := f.field (table.bytes src) f.symbol ofs .name
      let new := f.field (poolCells src ws table) f.symbol ofs .name
      SymbolRef src [] ws pool old new) :
    StoredRunpath.names f (table.bytes src) (pool.bytes src) =
      StoredRunpath.names f (table.bytes (emit src ws)) (pool.bytes (emit src ws)) := by
  have oldP : poolCells src [] pool=pool.bytes src :=
    (poolCells_emitted (src:=src) (ws:=[]) (by simp [Licensed]) pFit).symm
  have freshT := poolCells_emitted valid tFit
  have freshP := poolCells_emitted valid pFit
  have oldSize : (table.bytes src).size=table.len := by
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left tFit]; omega
  have newSize : (poolCells src ws table).size=table.len := Array.size_ofFn
  rw [freshT,freshP,←oldP]
  exact symbolTable f _ _ (by rw [oldSize,newSize]) (fun k lt => each k (by simpa only [newSize] using lt))

open Patchelf.Research.Soname
/-- The existing sourceNames fallback uses originalSpan, always obtainable on licensed backed spans. -/
theorem originalSpan_exists (valid : Licensed src ws []) (fit : s.pos+s.len≤src.size) :
    ∃ t, RuntimePathStop.originalSpan src ws s=.ok t := by
  unfold RuntimePathStop.originalSpan
  split
  · exact ⟨_,rfl⟩
  · simp only [demand,dif_pos valid,dif_pos fit,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl⟩

/-- This proves admission of the historical symbol reader from source name-index/cell obligations. -/
theorem sourceNames_admits (f : Format) (table pool : Span)
    (valid : Licensed src ws []) (tFit : table.pos+table.len≤src.size) (pFit : pool.pos+pool.len≤src.size)
    (each : ∀ k < table.len/f.symbol.size,
      let ofs := k*f.symbol.size
      SymbolRef src [] ws pool (f.field (table.bytes src) f.symbol ofs .name)
        (f.field (poolCells src ws table) f.symbol ofs .name)) :
    (RuntimePathStop.sourceNames f src ws table pool).isOk = true := by
  unfold RuntimePathStop.sourceNames
  split
  · rfl
  · obtain ⟨t,ht⟩ := originalSpan_exists valid tFit
    obtain ⟨p,hp⟩ := originalSpan_exists valid pFit
    rw [ht]
    simp only [bind,Except.bind]
    rw [hp]
    have tNew := (poolCells_emitted valid tFit).symm.trans t.property
    have pNew := (poolCells_emitted valid pFit).symm.trans p.property
    have pOld : poolCells src [] pool=pool.bytes src :=
      (poolCells_emitted (src:=src) (ws:=[]) (by simp [Licensed]) pFit).symm
    have oldSize : (table.bytes src).size=table.len := by simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left tFit]; omega
    have newSize : t.val.size=table.len := by rw [←tNew]; exact Array.size_ofFn
    have names (i : Fin ((table.bytes src).size/f.symbol.size)) :=
      (each i.val (by simpa only [oldSize] using i.isLt)).at.symm
    simp only [pOld,pNew,tNew] at names
    simp only [demand,newSize,oldSize,pure,Except.pure,dif_pos]
    simp only [dif_pos (fun i => congrArg _ (names i))]
    rfl
end Patchelf.Research.ForceRole
#print axioms Patchelf.Research.ForceRole.sourceNames_admits
