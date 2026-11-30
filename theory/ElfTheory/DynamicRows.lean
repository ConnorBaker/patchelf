import Editor.DynamicWire

namespace ElfTheory.DynamicRows
open Editor.Header Editor.Dynamic

abbrev scan (f : Format) (table : ByteArray) :=
  scanWords f table (table.size / (2*f.width)) 0 []

theorem scan_append_of_ok {f : Format} {body tail : ByteArray} {rs : List WordRow}
    (stopped : scan f body = .ok rs) : scan f (body ++ tail) = .ok rs := by
  simpa [scan] using scan_frame f body (body++tail) _ ((body++tail).size/(2*f.width)) 0 0 [] [] rs
    stopped (Nat.div_le_div_right (by simp)) (fun i hi => by
      simpa only [Nat.zero_add] using Named.cell_left f body tail i (Nat.mul_le_of_le_div _ _ _ hi))

theorem scan_contained {f : Format} {src : ByteArray} {pos small large : Nat} (bound : small ≤ large)
    (stopped : scan f (src.extract pos (pos+small)) = .ok rs) :
    scan f (src.extract pos (pos+large)) = .ok rs := by
  rw [ByteArray.extract_eq_extract_append_extract (pos+small) (by omega) (by omega)]
  exact scan_append_of_ok stopped

structure Plan where
  after : List WordRow
  bytes : ByteArray

/-- Encode the requested rows, retaining all original bytes after the new stop. -/
def write (f : Format) (table : ByteArray) (rows : List WordRow) :=
  prefixBytes f rows (table.extract (rows.length*(2*f.width)) table.size)

theorem write_reads (f : Format) (table : ByteArray) (live : List WordRow) (term : Nat)
    (active : ∀ r ∈ live, r.1 ≠ 0) (room : live.length < table.size / (2*f.width))
    (fits : ∀ r ∈ live ++ [(0,term)], r.1 < 256^f.width ∧ r.2 < 256^f.width) :
    let after := live ++ [(0,term)]
    (write f table after).size = table.size ∧ scan f (write f table after) = .ok after := by
  let after := live ++ [(0,term)]
  let s := 2*f.width
  have pos : 0 < s := by cases f with | mk wide big => cases wide <;> simp [s,Format.width,Format.pick]
  have bound : after.length*s ≤ table.size := (Nat.le_div_iff_mul_le pos).mp (by simpa [after] using Nat.succ_le_of_lt room)
  have reads (i) (hi : i < after.length) : Named.cellAt f (write f table after) i = .ok after[i] := by
    obtain ⟨a,b⟩ := fits after[i] (List.getElem_mem ..)
    simpa [write,s,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using prefix_cell f after (table.extract (after.length*s) table.size) i hi
  have finalSize : (write f table after).size = table.size := by
    unfold write
    rw [prefix_size]
    simp only [ByteArray.size_extract,Nat.min_self]
    exact Nat.add_sub_of_le bound
  refine ⟨finalSize,?_⟩
  apply scan_list
  · rw [finalSize]; exact room
  · exact active
  · intro j hj
    have cell := reads j (by simp [after]; omega)
    rw [List.getElem_append_left hj] at cell
    simpa [write,after,s] using cell
  · simpa [write,after,s] using reads live.length (by simp [after])

abbrev Fits (f : Format) (r : WordRow) :=
  r.1 ≠ 0 ∧ r.1 < 256^f.width ∧ r.2 < 256^f.width

theorem write_live (f : Format) (table : ByteArray) (live : List WordRow) (term : Nat)
    (room : live.length < table.size / (2*f.width)) (fits : ∀ r ∈ live, Fits f r) (stop : term < 256^f.width) :
    let after := live ++ [(0,term)]
    (write f table after).size = table.size ∧ scan f (write f table after) = .ok after :=
  write_reads f table live term (fun r h => (fits r h).1) room (by
    simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨fun r h => (fits r h).2,Nat.pow_pos (by decide),stop⟩)

abbrev accepts (xs : List WordRow) (keep : WordRow → Option Bool) :=
  xs.dropLast.all fun r => (keep r).isSome

private def ending (xs : List WordRow) (i : Nat) : WordRow := (0,(xs[i]?.getD (0,0)).2)

/-- The new stop takes the value at its original physical slot. -/
def image (f : Format) (table : ByteArray) (xs active : List WordRow) : Plan :=
  let after := active ++ [ending xs active.length]
  ⟨after,write f table after⟩

theorem fits_of_source {table : ByteArray} (read : scan f table = .ok xs) (m : r ∈ xs.dropLast) : Fits f r := by
  obtain ⟨live,term,rfl,_,active,original⟩ := scanned read
  simp only [List.dropLast_concat] at m
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp (List.mem_append_left [(0,term)] m)
  exact ⟨active _ m,Named.cellAt_bounded (original i h)⟩

theorem image_of_values {table : ByteArray} {rs : List WordRow} (read : scan f table = .ok xs)
    (fits : ∀ r ∈ rs, Fits f r) (len : rs.length ≤ xs.dropLast.length) :
    let p := image f table xs rs
    p.bytes.size = table.size ∧ scan f p.bytes = .ok p.after := by
  obtain ⟨live,term,rfl,room,_,original⟩ := scanned read
  simp only [List.dropLast_concat] at len
  let xs := live ++ [(0,term)]
  have fit : rs.length < xs.length := by simpa [xs] using Nat.lt_succ_of_le len
  have bound := (Named.cellAt_bounded (original rs.length fit)).2
  exact write_live f table rs ((xs[rs.length]?.getD (0,0)).2) (Nat.lt_of_le_of_lt len room) fits (by simpa [fit] using bound)

theorem image_of_source {table : ByteArray} {rs : List WordRow} (read : scan f table = .ok xs)
    (members : ∀ r ∈ rs, r ∈ xs.dropLast) (len : rs.length ≤ xs.dropLast.length) :
    let p := image f table xs rs
    p.bytes.size = table.size ∧ scan f p.bytes = .ok p.after :=
  image_of_values read (fun r h => fits_of_source read (members r h)) len

end ElfTheory.DynamicRows
