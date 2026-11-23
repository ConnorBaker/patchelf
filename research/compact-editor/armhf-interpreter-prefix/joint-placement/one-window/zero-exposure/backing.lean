namespace Editor.Header

/-- A readable initialized byte under this header's last-page ownership rule. -/
def loaded? (ps : Array Entry) (page va : Nat) (src : ByteArray) : Option UInt8 := do
  let p ← pageOwner ps page va
  guard (p.info &&& 4 != 0 && p.file.len ≤ p.extent)
  match fileOrigin p page va (va+1) with
  | some pos => src.data[pos]?
  | none => return 0

private theorem owner_tail {p : Entry} {page va : Nat} (pre post : Array Entry)
    (skip : ∀ x ∈ post, x.kind ≠ 1)
    (wins : p.kind = 1 ∧ 0 < p.extent ∧ p.va/page ≤ va/page ∧ va/page ≤ (p.va+p.extent-1)/page) :
    pageOwner (pre.push p ++ post) page va = some p := by
  let owns := fun (x : Entry) => x.kind == 1 && x.extent > 0 && x.va/page ≤ va/page && va/page ≤ (x.va+x.extent-1)/page
  have h : owns p := by simp [owns,wins.1,wins.2.1,wins.2.2.1,wins.2.2.2]
  have no : post.reverse.find? owns = none := Array.find?_eq_none.mpr (by
    intro x hx; simp [owns,skip x (by simpa using hx)])
  change (pre.push p ++ post).findRev? owns = _
  rw [Array.findRev?_eq_find?_reverse,Array.reverse_append,Array.find?_append,no]
  change (pre.push p).reverse.find? owns = _
  exact Array.findRev?_eq_find?_reverse.symm.trans (Array.findRev?_push_of_pos h)

/-- The old zero and the new physical obligation are both selected by the actual header. -/
theorem exposed_at (pre next post : Array Entry) (move : Entry → Area) (old : Entry) (page va off size : Nat)
    (src : ByteArray)
    (skip : ∀ x ∈ post, x.kind ≠ 1)
    (kind : old.kind = 1) (readable : old.info &&& 4 ≠ 0)
    (bss : old.file.len < old.extent) (past : old.va+old.file.len ≤ va)
    (owns : old.va/page ≤ va/page ∧ va/page ≤ (old.va+old.extent-1)/page)
    (larger : old.extent ≤ size) :
    let new := {old with file := ⟨off,size⟩, extent := size}
    loaded? (pre.push old ++ post) page va src = some 0 ∧
    ∀ file : ByteArray, loaded? (next.push new ++ post.map (fun x => {x with file := move x})) page va file = file.data[off/page*page+(va-old.va/page*page)]? := by
  let new := {old with file := ⟨off,size⟩, extent := size}
  have pos : 0 < old.extent := by omega
  have largerPos : 0 < size := by omega
  have hit := owner_tail pre post skip ⟨kind,pos,owns⟩
  have extended : va/page ≤ (new.va+new.extent-1)/page := Nat.le_trans owns.2 (Nat.div_le_div_right (by dsimp [new]; omega))
  have no (x : Entry) (hx : x ∈ post.map (fun r => {r with file := move r})) : x.kind ≠ 1 := by
    obtain ⟨r,mem,rfl⟩ := Array.mem_map.mp hx; exact skip r mem
  have hit' := owner_tail (p:=new) next _ no ⟨kind,largerPos,owns.1,extended⟩
  change _ ∧ ∀ file, loaded? (next.push new ++ post.map (fun x => {x with file := move x})) _ _ file = _
  constructor
  · simp [loaded?,hit,fileOrigin,guard,readable,Nat.le_of_lt bss,Nat.ne_of_lt bss,show ¬va+1 ≤ old.va+old.file.len by omega] <;> rfl
  · intro file; simp [loaded?,hit',fileOrigin,new,guard,readable,largerPos]
end Editor.Header
