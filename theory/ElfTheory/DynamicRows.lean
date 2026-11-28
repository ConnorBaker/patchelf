import Editor.DynamicWire

namespace ElfTheory.DynamicRows
open Editor.Header Editor.Dynamic

abbrev scan (f : Format) (table : ByteArray) :=
  scanWords f table (table.size / (2*f.width)) 0 []

structure Plan where
  after : List WordRow
  bytes : ByteArray

private def wire (f : Format) (r : WordRow) := f.encode r.1 f.width ++ f.encode r.2 f.width

private def serialize (f : Format) (rows : List WordRow) (tail : ByteArray) :=
  rows.foldl (fun acc r => acc ++ wire f r) .empty ++ tail

private theorem append_fold (xs : List α) (image : α → ByteArray) (acc suffix : ByteArray) :
    xs.foldl (fun acc x => acc ++ image x) acc ++ suffix = acc ++ xs.foldr (fun x a => image x ++ a) suffix := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,List.foldr_cons,ih,ByteArray.append_assoc]

private theorem serialize_reads (f : Format) (rows : List WordRow) (tail : ByteArray)
    (fits : ∀ r ∈ rows, r.1 < 256^f.width ∧ r.2 < 256^f.width) :
    (serialize f rows tail).size = rows.length*(2*f.width)+tail.size ∧
    ∀ i (h : i < rows.length), Named.cellAt f (serialize f rows tail) i = .ok rows[i] := by
  induction rows with
  | nil => simp [serialize]
  | cons r rs ih =>
    have width : (wire f r).size = 2*f.width := by simp [wire,encode_size,Nat.two_mul]
    have ⟨tag,val⟩ := fits r (by simp)
    obtain ⟨sz,rest⟩ := ih fun x hx => fits x (by simp [hx])
    rw [show serialize f (r::rs) tail = wire f r ++ serialize f rs tail by simp [serialize,append_fold]]
    refine ⟨by simp [width,sz,Nat.add_mul,Nat.add_comm,Nat.add_left_comm],?_⟩
    intro i hi
    cases i with
    | zero => rw [Named.cell_left _ _ _ 0 (by simp [width])]; simpa [wire,Nat.mod_eq_of_lt tag,Nat.mod_eq_of_lt val] using wire_pair f r.1 r.2
    | succ j => simpa [Nat.add_comm 1 j] using (Named.cell_right f (wire f r) _ 1 j (by simpa using width)).trans (rest j (by simpa using hi))

/-- Encode the requested rows, retaining all original bytes after the new stop. -/
def write (f : Format) (table : ByteArray) (rows : List WordRow) :=
  serialize f rows (table.extract (rows.length*(2*f.width)) table.size)

theorem write_reads (f : Format) (table : ByteArray) (live : List WordRow) (term : Nat)
    (active : ∀ r ∈ live, r.1 ≠ 0) (room : live.length < table.size / (2*f.width))
    (fits : ∀ r ∈ live ++ [(0,term)], r.1 < 256^f.width ∧ r.2 < 256^f.width) :
    let after := live ++ [(0,term)]
    (write f table after).size = table.size ∧ scan f (write f table after) = .ok after := by
  let after := live ++ [(0,term)]
  let s := 2*f.width
  have pos : 0 < s := by cases f with | mk wide big => cases wide <;> simp [s,Format.width,Format.pick]
  have bound : after.length*s ≤ table.size := (Nat.le_div_iff_mul_le pos).mp (by simpa [after] using Nat.succ_le_of_lt room)
  obtain ⟨sz,reads⟩ := serialize_reads f after (table.extract (after.length*s) table.size) fits
  have finalSize : (write f table after).size = table.size := by
    unfold write
    rw [sz]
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

private def choose (keep : WordRow → Option Bool) (xs : List WordRow) :=
  xs.filterMapM fun r => (keep r).map fun yes => if yes then some r else none

private theorem choose_spec (keep : WordRow → Option Bool) (xs : List WordRow) :
    choose keep xs = if xs.all (fun r => (keep r).isSome) then
      some (xs.filter fun r => keep r == some true) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [choose] at ih ⊢
    cases h : keep x with
    | none => simp [List.filterMapM_cons,h]
    | some b => cases b <;> cases tail : xs.all (fun r => (keep r).isSome) <;> simp [List.filterMapM_cons,h,ih,tail] <;> simp [h,tail]

abbrev accepts (xs : List WordRow) (keep : WordRow → Option Bool) :=
  xs.dropLast.all fun r => (keep r).isSome

private def ending (xs : List WordRow) (i : Nat) : WordRow := (0,(xs[i]?.getD (0,0)).2)

/-- The new stop takes the value at its original physical slot. -/
def image (f : Format) (table : ByteArray) (xs active : List WordRow) : Plan :=
  let after := active ++ [ending xs active.length]
  ⟨after,write f table after⟩

def select? (f : Format) (table : ByteArray) (keep : WordRow → Option Bool) (xs : List WordRow) :=
  (choose keep xs.dropLast).map (image f table xs)

theorem select_of_accepts {table : ByteArray} (total : accepts xs keep = true) :
    select? f table keep xs = some (image f table xs (xs.dropLast.filter (fun r => keep r == some true))) := by
  simp only [select?,choose_spec,ite_eq_left total,Option.map_some]

theorem select_iff {table : ByteArray} : (select? f table keep xs).isSome ↔ accepts xs keep = true := by
  unfold accepts
  cases h : xs.dropLast.all (fun r => (keep r).isSome) <;> simp [select?,choose_spec,h]

theorem select_reads {table : ByteArray} (read : scan f table = .ok xs) (h : select? f table keep xs = some p) :
    scan f p.bytes = .ok p.after ∧ p.bytes.size = table.size ∧
    p.after.dropLast = xs.dropLast.filter (fun r => keep r == some true) := by
  obtain ⟨active,term,shape,room,live,original⟩ := scanned read
  subst xs
  simp only [select?,List.dropLast_concat,choose_spec] at h
  split at h <;> simp at h
  subst p
  let xs := active ++ [(0,term)]
  let kept := active.filter (fun r => keep r == some true)
  let stop := ending xs kept.length
  have bound (r : WordRow) (mem : r ∈ xs) : r.1 < 256^f.width ∧ r.2 < 256^f.width := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    exact Named.cellAt_bounded (eq ▸ original i hi)
  have termFits : stop.2 < 256^f.width := by
    have inside : kept.length < xs.length := by simpa [xs,kept] using Nat.lt_succ_of_le (List.length_filter_le (fun r => keep r == some true) active)
    simpa [stop,ending,inside] using (bound xs[kept.length] (List.getElem_mem ..)).2
  obtain ⟨size,reads⟩ := write_reads f table kept stop.2
    (fun r hr => live r (List.mem_filter.mp hr).1)
    (Nat.lt_of_le_of_lt (List.length_filter_le ..) room) (by
      intro r hr
      obtain mem | last := List.mem_append.mp hr
      · exact bound _ (List.mem_append_left _ (List.mem_filter.mp mem).1)
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨Nat.pow_pos (by decide),termFits⟩)
  exact ⟨reads,size,by simp [image]⟩

end ElfTheory.DynamicRows
