import Patchelf.Elf.PrintedRunpath

namespace Patchelf.Elf.ClassView.PrintPath
open StoredRunpath
theorem read_terminated {src : ByteArray} {f : Format} {table : Span}
    {rows : List Row} (bounds : table.within src.size = true)
    (capacity : rows.length < table.len / f.dynamic.size)
    (cells : ∀ j : Fin rows.length,
      (scalarAt f src (f.dynamic.locate .tag (table.pos+j*f.dynamic.size)),
       scalarAt f src (f.dynamic.locate .value (table.pos+j*f.dynamic.size))) = rows[j])
    (live : ∀ r ∈ rows, r.1 ≠ 0)
    (stop : scalarAt f src (f.dynamic.locate .tag (table.pos+rows.length*f.dynamic.size)) = 0) :
    runtimeRows src f table = .ok rows := by
  simp only [runtimeRows,bounds,need,ite_true,bind,Except.bind,pure,Except.pure]
  exact active_prefix capacity (by simpa using cells) live (by simpa using stop)
#print axioms read_terminated
end Patchelf.Elf.ClassView.PrintPath
