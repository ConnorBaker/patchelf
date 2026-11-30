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


def extend (b : ByteArray) (index : Nat) (name : ByteArray) :=
  b ++ ByteArray.mk (Array.replicate (index-b.size) 0) ++ name.push 0

/-- Each original table retains its own old indexed spellings. -/
theorem retained {role : Role} (scan : DynamicRows.scan f raw = .ok rows)
    (old : Removal.roleNames k pools rows = some lines)
    (kept : k ≠ 0 ∧ k ≠ 5 ∧ k ≠ 10 ∧ k ≠ role.tag) (va size index term : Nat) (name : ByteArray) :
    Removal.roleNames k (pools.map (extend · index name)) (active rows va size index role ++ [(0,term)]) = some lines := by
  obtain ⟨_,_,shape,_⟩ := scanned scan
  have proj := projection shape va size index term k kept.1 role
  simp [kept.2.2.2,show rebind va size k = id by funext n; simp [rebind,kept.2.1,kept.2.2.1]] at proj
  unfold Removal.roleNames at old ⊢
  rw [proj,List.mapM_map]
  have s := Removal.mapM_image (op:=id) (g:=fun t => (NeededRead.values rows k).mapM (Indirect.spelling (extend t index name))) old fun t m os found => by
    simpa using Removal.mapM_image (op:=id) (g:=Indirect.spelling (extend t index name)) found fun i _ x h =>
      Indirect.spelling_retained (name.push 0) (Indirect.spelling_retained _ h)
  simpa [Function.comp_def] using s

theorem requested {role : Role} {pools : List ByteArray} {name : ByteArray} (scan : DynamicRows.scan f raw = .ok rows)
    (absent : NeededRead.values rows role.tag = []) (clean : 0 ∉ name.data)
    (bounds : ∀ t ∈ pools, t.size ≤ index) (count : pools.length = 3) (va size term : Nat) :
    Removal.roleNames role.tag (pools.map (extend · index name))
      (active rows va size index role ++ [(0,term)]) = some [[name],[name],[name]] := by
  obtain ⟨_,_,shape,_⟩ := scanned scan
  have proj := projection shape va size index term role.tag (by cases role <;> decide) role
  simp [absent] at proj
  have each (t : ByteArray) (h : t ∈ pools) : Indirect.spelling (extend t index name) index = some name := by
    let b := t ++ ByteArray.mk (Array.replicate (index-t.size) 0)
    have sz : b.size = index := by
      have le := bounds t h
      change t.data.size ≤ index at le
      dsimp only [b]
      rw [ByteArray.size_append]
      simp only [ByteArray.size, Array.size_replicate]
      omega
    simpa only [extend,Indirect.spelling,sz,Except.toOption,b] using congrArg Except.toOption (StringPool.allocated b name clean)
  unfold Removal.roleNames
  rw [proj,List.mapM_map]
  match pools with
  | [a,b,c] =>
    have ha := each a (by simp)
    have hb := each b (by simp)
    have hc := each c (by simp)
    simp [Function.comp_def,List.mapM_cons,ha,hb,hc]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at count

export Acquisition (reading_bind)

end ElfTheory.FirstPathSource
