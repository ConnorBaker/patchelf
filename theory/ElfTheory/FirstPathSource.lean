import ElfTheory.Removal

namespace ElfTheory.FirstPathSource
open Editor Editor.Dynamic

inductive Role where | path | soname
  deriving DecidableEq

def Role.tag : Role → Nat | .path => 29 | .soname => 14

private def rebind (va size tag old : Nat) := if tag == 5 then va else if tag == 10 then size else old

/-- The original order of DYNAMIC declarations survives the rebind. The
    first RUNPATH occupies the original terminating slot. -/
def active (rows : List Removal.Row) (va size index : Nat) (role := Role.path) : List Removal.Row :=
  rows.dropLast.map (fun (tag,old) => (tag,rebind va size tag old)) ++
    [(role.tag,index)]

/-- Selecting a tag after rebinding reads just the transformation for that tag. -/
private theorem projection {rs : List Removal.Row} (shape : rs = xs ++ [(0,origTerm)]) (va size index term k : Nat) (hz : k ≠ 0) (role := Role.path) :
    NeededRead.values (active rs va size index role ++ [(0,term)]) k =
      (NeededRead.values rs k).map (rebind va size k) ++ (if k = role.tag then [index] else []) := by
  subst rs
  simp only [active, List.dropLast_concat, NeededRead.values, List.filterMap_append,
    List.filterMap_map,List.map_append,List.map_filterMap]
  by_cases h : k = role.tag
  · subst k; simp +contextual [Function.comp_def, Ne.symm hz]
  · simp +contextual [Function.comp_def,Ne.symm h,Ne.symm hz,h]

/-- One more complete cell in the original table is enough for the format's
    ordinary encoder and strict reader. Its former operand survives at the stop. -/
theorem row_bytes {f : Header.Format} {raw : ByteArray} {rows : List Removal.Row}
    (read : DynamicRows.scan f raw = .ok rows) (room : rows.length < raw.size / (2*f.width))
    (next : Named.cellAt f raw rows.length = .ok (oldTag,term))
    (bounds : va < 256^f.width ∧ size < 256^f.width ∧ index < 256^f.width) (role := Role.path) :
    let after := active rows va size index role ++ [(0,term)]
    (DynamicRows.write f raw after).size = raw.size ∧
      DynamicRows.scan f (DynamicRows.write f raw after) = .ok after := by
  obtain ⟨xs,t,rfl,_,_,_⟩ := scanned read
  have fits (r : Removal.Row) (h : r ∈ xs) := DynamicRows.fits_of_source read (by simpa using h)
  have tag : role.tag < 256^f.width := by rcases f with ⟨w,b⟩; cases w <;> cases b <;> cases role <;> decide
  apply DynamicRows.write_reads
  · intro r hr
    simp only [active,List.dropLast_concat,List.mem_append,List.mem_map,List.mem_singleton] at hr
    rcases hr with ⟨⟨k,v⟩,mem,rfl⟩ | rfl
    · exact (fits (k,v) mem).1
    · exact (by cases role <;> decide : role.tag ≠ 0)
  · simpa [active] using room
  · intro r hr
    simp only [active,List.dropLast_concat,List.mem_append,List.mem_map,List.mem_singleton] at hr
    rcases hr with (⟨⟨k,v⟩,mem,rfl⟩ | rfl) | rfl
    · exact ⟨(fits _ mem).2.1,by unfold rebind; split <;> first | exact bounds.1 | split <;> first | exact bounds.2.1 | exact (fits _ mem).2.2⟩
    · exact ⟨tag,bounds.2.2⟩
    · exact ⟨Nat.pow_pos (by decide),(Named.cellAt_bounded next).2⟩

/-- A retained tag keeps its original indices and every successfully decoded spelling. -/
theorem retained {role : Role} (scan : DynamicRows.scan f raw = .ok rows)
    (old : Removal.roleNames k [pool,pool,pool] rows = some lines)
    (kept : k ≠ 0 ∧ k ≠ 5 ∧ k ≠ 10 ∧ k ≠ role.tag) (va size index term : Nat) (suffix : ByteArray) :
    let out := pool ++ suffix
    Removal.roleNames k [out,out,out] (active rows va size index role ++ [(0,term)]) = some lines := by
  obtain ⟨xs,t,shape,_⟩ := scanned scan
  have proj := projection shape va size index term k kept.1 role
  simp [kept.2.2.2,show rebind va size k = id by funext n; simp [rebind,kept.2.1,kept.2.2.1]] at proj
  cases ns : (NeededRead.values rows k).mapM (Indirect.spelling pool) with
  | none => simp [Removal.roleNames,ns] at old
  | some ns' =>
    have same := Removal.mapM_image (op:=id) ns (fun _ _ _ h => Indirect.spelling_retained suffix h)
    simp_all [Removal.roleNames]

/-- Under a common original table the same old indices return the same NEEDED
    lines on every route. The first new path reads the appended terminated name. -/
theorem names {role : Role} {rows : List Removal.Row} {pool name : ByteArray} {lines : List (List ByteArray)}
    (scan : DynamicRows.scan f raw = .ok rows)
    (old : Removal.names [pool,pool,pool] rows = some lines)
    (absent : NeededRead.values rows role.tag = []) (clean : 0 ∉ name.data) (va size term : Nat) :
    let payload := pool ++ name.push 0
    let rs := active rows va size pool.size role ++ [(0,term)]
    Removal.names [payload,payload,payload] rs = some lines ∧
      Removal.roleNames role.tag [payload,payload,payload] rs = some [[name],[name],[name]] := by
  obtain ⟨xs,t,shape,_⟩ := scanned scan
  have need := retained (role := role) scan old (by cases role <;> decide) va size pool.size term (name.push 0)
  have path := projection shape va size pool.size term role.tag (by cases role <;> decide) role
  simp [show rebind va size role.tag = id by cases role <;> rfl] at path
  have fresh : Indirect.spelling (pool ++ name.push 0) pool.size = some name :=
    congrArg Except.toOption (StringPool.allocated pool name clean)
  exact ⟨need,by simp [Removal.roleNames,path,absent,fresh]⟩

export Acquisition (reading_bind)

/-- Once the three directory routes select the supplied area, the actual bounded
    reader obtains all three tables from the appended bytes, including the NUL. -/
theorem pools {role : Role} {g : Removal.Roots} {file name pool : ByteArray} {a : Header.Area}
    (rows : List Removal.Row) (shape : rows = xs ++ [(0,t)]) (index term : Nat)
    (oneVa : NeededRead.values rows 5 = [beforeVA]) (oneLen : NeededRead.values rows 10 = [beforeLen])
    (named : g.strings = a) (linked : g.linked = a)
    (mapping : (NeededRead.mapped g.programs va a.len g.pages).run.run file = .ok a)
    (width : a.len = (pool ++ name.push 0).size)
    (stored : a.bytes file = pool ++ name.push 0) :
    (Removal.pools g (Removal.key (active rows va a.len index role ++ [(0,term)]))).run.run file =
      .ok [pool ++ name.push 0,pool ++ name.push 0,pool ++ name.push 0] := by
  subst rows
  have pointer := projection (xs := xs) (origTerm := t) rfl va a.len index term 5 (by decide) role
  have length := projection (xs := xs) (origTerm := t) rfl va a.len index term 10 (by decide) role
  rw [oneVa] at pointer
  rw [oneLen] at length
  have ptr : 5 ≠ role.tag := by cases role <;> decide
  have sz : 10 ≠ role.tag := by cases role <;> decide
  simp [rebind,ptr,sz] at pointer length
  simp only [Removal.pools,Removal.key,pointer,length,named,linked]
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

theorem installed (src raw payload : ByteArray) (pos slot : Nat) (metadata : Header.Writes)
    (room : pos+raw.size ≤ src.size) (start : slot ≤ src.size)
    (apart : pos+raw.size ≤ slot ∨ slot+payload.size ≤ pos)
    (bounded : ∀ w ∈ metadata, w.1+w.2.size ≤ src.size) :
    let out := Header.emit src (metadata ++ [(slot,payload),(pos,raw)])
    (Header.Area.mk pos raw.size).bytes out = raw ∧
      (Header.Area.mk slot payload.size).bytes out = payload ∧ out.size = max src.size (slot+payload.size) := by
  let baseFile := Header.emit src metadata
  have sz : baseFile.size = src.size := OldStorage.emit_bounded_size src metadata bounded
  let stage := payload.copySlice 0 baseFile slot payload.size
  obtain ⟨pay,stageSize⟩ := OldStorage.copy_window baseFile payload slot
  simp only [Nat.min_eq_left (show slot ≤ baseFile.size by omega)] at pay stageSize
  change (Header.Area.mk slot payload.size).bytes stage = payload at pay
  change stage.size = _ at stageSize
  rw [sz] at stageSize
  have output : Header.emit src (metadata ++ [(slot,payload),(pos,raw)]) = Header.emit stage [(pos,raw)] := by
    simp only [Header.emit,List.foldl_append,List.foldl_cons,List.foldl_nil,baseFile,stage]
  rw [output]
  obtain ⟨dynamic,final⟩ := OldStorage.copy_window stage raw pos
  simp only [Nat.min_eq_left (show pos ≤ stage.size by omega)] at dynamic final
  refine ⟨dynamic,?_,final.trans (by omega)⟩
  let a := Header.Area.mk slot payload.size
  exact (OldStorage.emit_apart stage [(pos,raw)] a (by dsimp [a,Header.Area.stop]; omega)
    (by simpa [a,Header.Area.stop,or_comm] using apart)).trans pay

end ElfTheory.FirstPathSource
