import ElfTheory.ResidentPool

namespace ElfTheory.FirstPathSource
open Editor Editor.Dynamic

/-- The original order of DYNAMIC declarations survives the rebind. The
    first RUNPATH occupies the original terminating slot. -/
def active (rows : List Removal.Row) (va size index : Nat) : List Removal.Row :=
  rows.dropLast.map (fun (tag,old) => (tag,ResidentPool.operand tag old va size)) ++
    [(29,index)]

/-- Values outside the two rebinding fields survive in order. RUNPATH adds
    one final index, and the terminating operand has no string consumer. -/
private theorem values {rs : List Removal.Row} (old : rs = xs ++ [(0,oldTerm)]) (va size index term t : Nat)
    (role : t ≠ 0 ∧ t ≠ 5 ∧ t ≠ 10) :
    NeededRead.values (active rs va size index ++ [(0,term)]) t =
      NeededRead.values rs t ++ (if t = 29 then [index] else []) := by
  subst rs
  simp only [active,ResidentPool.operand,List.dropLast_concat,NeededRead.values,List.filterMap_append,List.filterMap_map]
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
    simp only [active,ResidentPool.operand,List.dropLast_concat,List.mem_append,List.mem_map,List.mem_singleton] at hr
    rcases hr with ⟨⟨k,v⟩,mem,rfl⟩ | rfl
    · exact live (k,v) mem
    · exact (by decide : (29 : Nat) ≠ 0)
  · simpa [active] using room
  · intro r hr
    simp only [active,ResidentPool.operand,List.dropLast_concat,List.mem_append,List.mem_map,List.mem_singleton] at hr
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
    simp only [active,ResidentPool.operand,List.dropLast_concat,Removal.key,NeededRead.values,List.filterMap_filter,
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

/-- A placed write realizes its own window and extends the source exactly when needed. -/
theorem window (b raw : ByteArray) (pos : Nat) (fits : pos ≤ b.size) :
    let out := Header.emit b [(pos,raw)]
    (Header.Area.mk pos raw.size).bytes out = raw ∧ out.size = max b.size (pos+raw.size) := by
  change (Header.Area.mk pos raw.size).bytes (raw.copySlice 0 b pos raw.size) = _ ∧ _ = _
  have written : raw.copySlice 0 b pos raw.size = (b.extract 0 pos ++ raw) ++ b.extract (pos+raw.size) b.size := by
    simp [ByteArray.copySlice_eq_append]
  have left : (b.extract 0 pos).size = pos := by simp [ByteArray.size_extract,Nat.min_eq_left fits]
  constructor
  · rw [written]
    change ((b.extract 0 pos ++ raw) ++ _).extract pos (pos+raw.size) = _
    rw [show pos+raw.size = (b.extract 0 pos ++ raw).size by simp [left],ByteArray.extract_append_size_left]
    exact ByteArray.extract_append_eq_right left.symm ByteArray.size_append
  · change (raw.copySlice 0 b pos raw.size).size = _
    rw [written]
    simp only [ByteArray.size_append,left,ByteArray.size_extract,Nat.min_self]
    omega

/-- Solve the size equation for a sparse placement from its offsets and widths.
    Each window starts in the file constructed so far and survives later writes. -/
def layout : Nat → Header.Writes → Option Nat
  | size, [] => some size
  | size, (pos,raw) :: ws =>
    if pos ≤ size && ws.all (fun (q,b) => pos+raw.size ≤ q || q+b.size ≤ pos) then
      layout (max size (pos+raw.size)) ws else none

theorem installed (src : ByteArray) (ws : Header.Writes) {size : Nat}
    (placed : layout src.size ws = some size) :
    (Header.emit src ws).size = size ∧ ∀ (w : Nat × ByteArray), w ∈ ws →
      (Header.Area.mk w.1 w.2.size).bytes (Header.emit src ws) = w.2 := by
  induction ws generalizing src with
  | nil => simpa [layout,Header.emit,List.foldl_nil] using placed
  | cons w ws ih =>
    obtain ⟨pos,raw⟩ := w
    simp only [layout] at placed
    split at placed <;> try contradiction
    rename_i accepted
    obtain ⟨start,apart⟩ := Bool.and_eq_true_iff.mp accepted
    have ⟨field,width⟩ := window src raw pos (of_decide_eq_true start)
    let next := Header.emit src [(pos,raw)]
    have cap : layout next.size ws = some size := width ▸ placed
    obtain ⟨last,fields⟩ := ih next cap
    refine ⟨last,fun w inside => ?_⟩
    rcases List.mem_cons.mp inside with rfl | m
    · have permitted : Header.preserves next [⟨pos,raw.size⟩] ws := by
        simp only [Header.preserves,List.all_eq_true,List.all_cons,List.all_nil,Bool.and_true]
        intro ⟨q,b⟩ m
        have disj := List.all_eq_true.mp apart (q,b) m
        simp only [Bool.or_eq_true,decide_eq_true_eq] at disj
        simp [Header.Area.stop]; left; change min (q+b.size) (pos+raw.size) ≤ max q pos; omega
      exact (OldStorage.emit_keeps next _ _ _ permitted (by simp) (by
        change pos+raw.size ≤ (Header.emit src [(pos,raw)]).size; rw [width]; omega)).trans field
    · exact fields w m

end ElfTheory.FirstPathSource
