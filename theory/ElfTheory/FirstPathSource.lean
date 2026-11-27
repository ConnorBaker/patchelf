import ElfTheory.Removal

namespace ElfTheory.FirstPathSource
open Editor Editor.Dynamic

/-- The original order of DYNAMIC declarations survives the rebind. The
    first RUNPATH occupies the original terminating slot. -/
def active (rows : List Removal.Row) (va size index : Nat) : List Removal.Row :=
  rows.dropLast.map (fun (tag,old) => (tag,if tag == 5 then va else if tag == 10 then size else old)) ++
    [(29,index)]

/-- Values outside the two rebinding fields survive in order. RUNPATH adds
    one final index, and the terminating operand has no string consumer. -/
private theorem values {rs : List Removal.Row} (old : rs = xs ++ [(0,oldTerm)]) (va size index term t : Nat)
    (role : t ≠ 0 ∧ t ≠ 5 ∧ t ≠ 10) :
    NeededRead.values (active rs va size index ++ [(0,term)]) t =
      NeededRead.values rs t ++ (if t = 29 then [index] else []) := by
  subst rs
  simp only [active,List.dropLast_concat,NeededRead.values,List.filterMap_append,List.filterMap_map]
  have unchanged : ∀ r : Removal.Row,
      (if r.1 == t then some (if r.1 == 5 then va else if r.1 == 10 then size else r.2) else none) =
      (if r.1 == t then some r.2 else none) := by
    intro r
    by_cases h : r.1 = t <;> simp [h,role.2.1,role.2.2]
  simp only [beq_iff_eq] at unchanged
  have stop : ¬ 0 = t := Ne.symm role.1
  by_cases h : t = 29
  · subst t; simp [Function.comp_def,unchanged]
  · simp [Function.comp_def,unchanged,stop,h,Ne.symm h]

/-- One more complete cell in the original table is enough for the format's
    ordinary encoder and strict reader. Its former operand survives at the stop. -/
theorem row_bytes {f : Header.Format} {raw : ByteArray} {rows : List Removal.Row}
    (read : DynamicRows.scan f raw = .ok rows) (room : rows.length < raw.size / (2*f.width))
    (next : Named.cellAt f raw rows.length = .ok (oldTag,term))
    (bounds : va < 256^f.width ∧ size < 256^f.width ∧ index < 256^f.width) :
    let after := active rows va size index ++ [(0,term)]
    (DynamicRows.write f raw after).size = raw.size ∧
      DynamicRows.scan f (DynamicRows.write f raw after) = .ok after := by
  obtain ⟨xs,t,rfl,_,live,cells⟩ := scanned read
  have bounded (r : Removal.Row) (mem : r ∈ xs) : r.1 < 256^f.width ∧ r.2 < 256^f.width := by
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp mem
    have cell := cells j (by simp; omega)
    rw [List.getElem_append_left h] at cell
    exact Named.cellAt_bounded cell
  have tag : 29 < 256^f.width := by rcases f with ⟨w,b⟩; cases w <;> cases b <;> decide
  apply DynamicRows.write_reads
  · intro r hr
    simp only [active,List.dropLast_concat,List.mem_append,List.mem_map,List.mem_singleton] at hr
    rcases hr with ⟨⟨k,v⟩,mem,rfl⟩ | rfl
    · exact live (k,v) mem
    · exact (by decide : (29 : Nat) ≠ 0)
  · simpa [active] using room
  · intro r hr
    simp only [active,List.dropLast_concat,List.mem_append,List.mem_map,List.mem_singleton] at hr
    rcases hr with (⟨⟨k,v⟩,mem,rfl⟩ | rfl) | rfl
    · exact ⟨(bounded _ mem).1,by split <;> first | exact bounds.1 | split <;> first | exact bounds.2.1 | exact (bounded _ mem).2⟩
    · exact ⟨tag,bounds.2.2⟩
    · exact ⟨Nat.pow_pos (by decide),(Named.cellAt_bounded next).2⟩

/-- Under a common original table the same old indices return the same NEEDED
    lines on every route. The first new path reads the appended terminated name. -/
theorem names {rows : List Removal.Row} {pool name : ByteArray} {lines : List (List ByteArray)}
    (scan : DynamicRows.scan f raw = .ok rows)
    (old : Removal.names [pool,pool,pool] rows = some lines)
    (absent : NeededRead.values rows 29 = []) (clean : 0 ∉ name.data) (va size term : Nat) :
    let payload := pool ++ name.push 0
    let rs := active rows va size pool.size ++ [(0,term)]
    Removal.names [payload,payload,payload] rs = some lines ∧
      Removal.roleNames 29 [payload,payload,payload] rs = some [[name],[name],[name]] := by
  obtain ⟨xs,t,shape,_⟩ := scanned scan
  have need := values shape va size pool.size term 1 (by decide)
  have path := values shape va size pool.size term 29 (by decide)
  have fresh : Indirect.spelling (pool ++ name.push 0) pool.size = some name :=
    congrArg Except.toOption (StringPool.allocated pool name clean)
  cases ns : (NeededRead.values rows 1).mapM (Indirect.spelling pool) with
  | none => simp [Removal.names,Removal.roleNames,ns] at old
  | some ns' =>
    have same := Removal.mapM_image (op:=id) ns (fun _ _ _ h => Indirect.spelling_retained (name.push 0) h)
    simp_all [Removal.names,Removal.roleNames]

/-- Each original DT_STRTAB or DT_STRSZ occurrence is rebound in place. -/
private theorem metadata_values (xs : List Removal.Row) (origTerm va size index term k : Nat)
    (kind : k = 5 ∨ k = 10) :
    NeededRead.values (Removal.key (active (xs ++ [(0,origTerm)]) va size index ++ [(0,term)])) k =
      (NeededRead.values (xs ++ [(0,origTerm)]) k).map (fun _ => if k = 5 then va else size) := by
  rcases kind with rfl | rfl <;>
    simp only [active,List.dropLast_concat,Removal.key,NeededRead.values,List.filterMap_filter,
      List.filterMap_append,List.filterMap_map,List.map_append,List.map_filterMap] <;>
    simp [Function.comp_def] <;> congr 1 <;> funext ⟨t,v⟩ <;>
    by_cases h : t = 5 <;> by_cases j : t = 10 <;> simp [h,j]

/-- Evaluating an ELF acquisition in one view commutes with monadic bind. -/
theorem reading_bind (v : Header.View) (x : Acquisition.Reading α) (k : α → Acquisition.Reading β) :
    (x >>= k).run.run v = (x.run.run v >>= fun y => (k y).run.run v) := by
  simp only [ExceptT.run_bind]
  rw [show ∀ {α β} (q : Acquisition.Query α) (k : α → Acquisition.Query β),
    (q >>= k).run v = (k (q.run v)).run v from fun q k => Acquisition.Query.run_bind q k _]
  cases x.run.run v <;> rfl

/-- Once the three directory routes select the EOF area, the actual bounded
    reader obtains all three tables from the appended bytes, including the NUL. -/
theorem pools {g : Removal.Roots} {file name pool : ByteArray} {a : Header.Area}
    (rows : List Removal.Row) (shape : rows = xs ++ [(0,t)]) (index term : Nat)
    (oneVa : NeededRead.values rows 5 = [beforeVA]) (oneLen : NeededRead.values rows 10 = [beforeLen])
    (named : g.strings = a) (linked : g.linked = a)
    (mapping : (NeededRead.mapped g.programs va a.len g.pages).run.run file = .ok a)
    (width : a.len = (pool ++ name.push 0).size)
    (stored : a.bytes file = pool ++ name.push 0) :
    (Removal.pools g (Removal.key (active rows va a.len index ++ [(0,term)]))).run.run file =
      .ok [pool ++ name.push 0,pool ++ name.push 0,pool ++ name.push 0] := by
  subst rows
  have pointer := metadata_values xs t va a.len index term 5 (.inl rfl)
  have length := metadata_values xs t va a.len index term 10 (.inr rfl)
  rw [oneVa] at pointer
  rw [oneLen] at length
  simp only [List.map_cons,List.map_nil,ite_true] at pointer
  simp only [List.map_cons,List.map_nil,ite_false,show ¬(10:Nat) = 5 by decide] at length
  simp only [Removal.pools,pointer,length,named,linked]
  let take (r : Header.Area) : Acquisition.Reading ByteArray := do
    let b ← Acquisition.fetch r
    unless b.size == r.len && r.len > 0 && b[r.len-1]? == some 0 do throw "invalid bounded string table"
    return b
  change ((NeededRead.mapped g.programs va a.len g.pages >>= fun table => [a,a,table].mapM take).run.run file) = _
  rw [reading_bind,mapping]
  change ([a,a,a].mapM take).run.run file = _
  have last : (pool ++ name.push 0)[a.len-1]? = some 0 := by
    rw [width]
    simp [ByteArray.getElem_eq_getElem_data]
    exact Array.getElem_push_eq ..
  have live : 0 < a.len := by simp [width]; omega
  have ready : ((a.bytes file).size == a.len && decide (a.len > 0) && (a.bytes file)[a.len-1]? == some 0) = true := by
    simp [stored,← width,last,live]
  have takeOne : (take a).run.run file = .ok (pool ++ name.push 0) := by
    unfold take
    rw [reading_bind]
    change ((if _ then _ else _) : Acquisition.Reading ByteArray).run.run file = _
    simp only [Header.View.area_source,ready,ite_true]; exact congrArg Except.ok stored
  have pureRun {α : Type} (x : α) : (pure x : Acquisition.Reading α).run.run file = .ok x := rfl
  have ok {α β : Type} (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
  simp only [List.mapM,List.mapM.loop,reading_bind,takeOne,pureRun,ok,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append]

/-- Earlier metadata writes may agree or overlap. Writing the bounded DYNAMIC
    row after the EOF append preserves the complete appended bytes. -/
theorem installed (src raw payload : ByteArray) (pos : Nat) (metadata : Header.Writes)
    (room : pos + raw.size ≤ src.size) (bounded : ∀ w ∈ metadata, w.1+w.2.size ≤ src.size) :
    let out := Header.emit src (metadata ++ [(src.size,payload),(pos,raw)])
    (Header.Area.mk pos raw.size).bytes out = raw ∧
      (Header.Area.mk src.size payload.size).bytes out = payload ∧ out.size = src.size+payload.size := by
  have size (b : ByteArray) (ws : Header.Writes) (h : ∀ w ∈ ws, w.1+w.2.size ≤ b.size) :
      (Header.emit b ws).size = b.size := by
    induction ws generalizing b with
    | nil => rfl
    | cons w rest ih =>
      have fit := h w (by simp)
      have width : (w.2.copySlice 0 b w.1 w.2.size).size = b.size := by
        simp [ByteArray.copySlice_eq_append,ByteArray.size_extract]; omega
      exact (ih _ (fun x hx => width ▸ h x (by simp [hx]))).trans width
  have sz := size src metadata bounded
  let staged := Header.emit src metadata ++ payload
  have stSize : staged.size = src.size+payload.size := by simp [staged,sz]
  have out : Header.emit src (metadata ++ [(src.size,payload),(pos,raw)]) = Header.emit staged [(pos,raw)] := by
    have eof (b : ByteArray) : payload.copySlice 0 b b.size payload.size = b ++ payload := by
      have empty : b.extract (b.size+payload.size) b.size = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
      simp [ByteArray.copySlice_eq_append,empty]
    change _ = raw.copySlice 0 staged pos raw.size
    simp only [Header.emit,List.foldl_append,List.foldl_nil,List.foldl_cons,← sz]
    rw [show List.foldl _ src metadata = Header.emit src metadata from rfl,eof]
  rw [out]
  obtain ⟨pre,old,post,start,width,orig,put⟩ := Header.splitWrite staged raw pos (by omega)
  have rawAt : (Header.Area.mk pos raw.size).bytes (Header.emit staged [(pos,raw)]) = raw := by
    change (Header.Area.mk pos raw.size).bytes (raw.copySlice 0 staged pos raw.size) = _
    rw [← put,← start]
    simp [Header.Area.bytes, Header.Area.stop,ByteArray.append_assoc,ByteArray.extract_append,
      ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_right (pre.size+raw.size) pre.size)]
  have suffix : (Header.Area.mk src.size payload.size).bytes staged = payload :=
    ByteArray.extract_append_eq_right sz.symm (by rw [sz]; rfl)
  refine ⟨rawAt,(OldStorage.emit_keeps staged [(pos,raw)] [⟨src.size,payload.size⟩] _
    (by simp [Header.preserves,Header.Area.stop]; left; change min (pos+raw.size) (src.size+payload.size) ≤ max pos src.size; omega) (by simp) (by simp [Header.Area.stop,stSize])).trans suffix,?_⟩
  exact (size staged [(pos,raw)] (by simpa using (show pos+raw.size ≤ staged.size by omega))).trans stSize

end ElfTheory.FirstPathSource
