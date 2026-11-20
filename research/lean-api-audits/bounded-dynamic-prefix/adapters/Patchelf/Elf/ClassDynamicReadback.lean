module
public import Patchelf.Elf.ClassViewFrame
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView.DynamicRows

theorem decode_rows (f : Format) (bytes : ByteArray) (span : Span) (rows : Array (Nat × Nat))
    (inside : span.within bytes.size) (whole : span.len % f.dynamic.size = 0)
    (room : rows.size < span.len/f.dynamic.size)
    (active : ∀ i : Fin rows.size, rows[i].1 ≠ 0 ∧
      f.field bytes f.dynamic (span.pos+i.val*f.dynamic.size) .tag = rows[i].1 ∧
      f.field bytes f.dynamic (span.pos+i.val*f.dynamic.size) .value = rows[i].2)
    (stop : f.field bytes f.dynamic (span.pos+rows.size*f.dynamic.size) .tag = 0) :
    f.rows bytes span = .ok rows := by
  let read i := (f.field bytes f.dynamic (span.pos+i*f.dynamic.size) .tag,
    f.field bytes f.dynamic (span.pos+i*f.dynamic.size) .value)
  have eq := dynamicPrefix_of_stop (read := read) (xs := rows.toList) (i := 0) (by simpa using room)
    (fun j => by simpa [read] using Prod.ext (active j).2.1 (active j).2.2)
    (fun x hx => by obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx; exact (active ⟨i,hi⟩).1)
    (by simpa [read] using stop)
  have aeq := congrArg List.toArray eq
  simp only [Array.toArray_toList] at aeq
  unfold read at aeq
  simp [Format.rows,inside,whole,aeq,room]; rfl
end Patchelf.Elf.ClassView.DynamicRows
