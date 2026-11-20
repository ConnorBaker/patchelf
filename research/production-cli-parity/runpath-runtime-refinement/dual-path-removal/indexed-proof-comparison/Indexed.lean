module
public import Patchelf.Elf.ClassDynamicRows
import all Patchelf.Elf.ClassDynamicRows
import all Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView
@[expose] public section
namespace IndexedRemoval

def selected (table : DynamicRows.Table) := table.rows.zipIdx.filter (fun entry => DynamicRows.retained entry.1)

theorem selected_origin (member : (row,i) ∈ selected table) :
    i < table.rows.size ∧ row = table.rows[i]'(Array.mem_zipIdx' (Array.mem_filter.mp member).1).1 ∧
      DynamicRows.retained row = true := by
  obtain ⟨entry,kept⟩ := Array.mem_filter.mp member
  exact ⟨(Array.mem_zipIdx' entry).1,(Array.mem_zipIdx' entry).2,kept⟩

theorem selected_rows (table : DynamicRows.Table) :
    (selected table).map Prod.fst = table.rows.filter DynamicRows.retained := by
  change (table.rows.zipIdx.filter (DynamicRows.retained ∘ Prod.fst)).map Prod.fst = _
  rw [← Array.filter_map,Array.zipIdx_map_fst]

def assignments (src : ByteArray) (f : Format) (table : DynamicRows.Table) : Except String StoredNeeded.Words := do
  let kept := selected table
  let words ← kept.zipIdx.toList.mapM fun ((row,i),keep) => do
    let origin := table.span.pos+i*f.dynamic.size
    let mut bytes := (Span.mk origin f.dynamic.size).bytes src
    if keep != i && row.1 == 0x70000035 then
      bytes ← f.put bytes f.dynamic 0 .value ((row.2+(i-keep)*f.dynamic.size) % 256^f.word)
    return (⟨table.span.pos+keep*f.dynamic.size,f.dynamic.size⟩,bytes)
  return (⟨table.span.pos+(kept.size+1)*f.dynamic.size,(table.rows.size-kept.size)*f.dynamic.size⟩,
    ByteArray.mk (Array.replicate ((table.rows.size-kept.size)*f.dynamic.size) 0)) ::
    (⟨table.span.pos+kept.size*f.dynamic.size,f.dynamic.size⟩,
      (Span.mk (table.span.pos+table.rows.size*f.dynamic.size) f.dynamic.size).bytes src) :: words.reverse

end IndexedRemoval
