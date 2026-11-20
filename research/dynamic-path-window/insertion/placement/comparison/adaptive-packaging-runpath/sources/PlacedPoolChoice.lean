import SingleSourcePlacedText
namespace ElfDenotation.PlacedPoolChoice
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval SingleSourcePlacedText
abbrev Ranges := List (Nat × Nat)
def writes (payload : Payload) (owner : Program) (text : RoleCore.Text) (idx : Nat) : Ranges :=
  [(payload.pool.offset+idx,text.val.length+1),(owner.offset.val+payload.rows.length*16,16)]
structure Plan (source : Buffer) (text : RoleCore.Text) (extra : Ranges → Bool) where
  idx : Nat
  order : ByteOrder
  header : HeaderValues .elf64
  programs : List Program
  payload : Payload
  owner : Program
  last : NameOnly.RuntimeCore.Dynamic
  head : runtimeHeader source = .ok (order,header)
  table : readPrograms source order header = .ok programs
  decoded : SharedDynamicFormat.decode owners source order programs = .ok payload
  selected : programs.filter (fun p=>p.kind.val==2) = [owner]
  resources : Resources idx source order header payload owner text last
  checked : extra (writes payload owner text idx) = true

def Plan.result (p : Plan source text extra) :=
  realize p.head p.table p.decoded p.selected p.resources

private def pick (tail size : Nat) (f : Nat → Option α) :=
  match f tail with
  | some p => some p
  | none => (List.range size).findSome? f

private theorem pick_some (inside : idx<size) (hit : f idx=some p) :
    (pick tail size f).isSome := by
  unfold pick
  split
  · rfl
  · exact List.findSome?_isSome_iff.mpr ⟨idx,List.mem_range.mpr inside,by simp [hit]⟩

/-- Source readers execute once. Candidate checks use only their captured values,
    zero bytes and the enclosing caller's already-elected footprint predicate. -/
def choose (source : Buffer) (text : RoleCore.Text) (extra : Ranges → Bool) :
    Except String (Plan source text extra) := do
  let head ← MonadAttach.attach (runtimeHeader source)
  let table ← MonadAttach.attach (readPrograms source head.val.1 head.val.2)
  let parsed ← MonadAttach.attach (SharedDynamicFormat.decode owners source head.val.1 table.val)
  match selected : table.val.filter (fun p=>p.kind.val==2) with
  | [owner] =>
    let last ← MonadAttach.attach (((Schema.readRow head.val.1 (dynamic .elf64)
      (owner.offset.val+(parsed.val.rows.length+1)*16)).run source).value)
    letI : Decidable (((Schema.readRow head.val.1 (dynamic .elf64)
      (owner.offset.val+(parsed.val.rows.length+1)*16)).run source).value = .ok last.val) :=
      isTrue last.property
    let candidate (idx : Nat) : Option (Plan source text extra) :=
      if g : Resources idx source head.val.1 head.val.2 parsed.val owner text last.val then
        if ok : extra (writes parsed.val owner text idx) then
          some ⟨idx,head.val.1,head.val.2,table.val,parsed.val,owner,last.val,
            head.property,table.property,parsed.property,selected,g,ok⟩
        else none
      else none
    match pick (parsed.val.pool.size-(text.val.length+1)) parsed.val.pool.size candidate with
    | some p => return p
    | none => throw "no compatible vacant runtime string span"
  | _ => throw "expected one runtime DYNAMIC"

def set (source : Buffer) (text : RoleCore.Text) (extra : Ranges → Bool) := do
  let p ← choose source text extra
  return p.result.target
theorem choose_useful (p : Plan source text extra) : (choose source text extra).isOk := by
  classical
  rcases p with ⟨idx,o,h,ps,payload,owner,last,hh,hp,hd,ho,g,ok⟩
  simp only [choose,SharedLoadGeometry.attach_ok _ hh,SharedLoadGeometry.attach_ok _ hp,
    SharedLoadGeometry.attach_ok _ hd,Bind.bind,Except.bind]
  split
  next elected selected =>
    obtain rfl := List.cons.inj (selected.symm.trans ho) |>.1
    have lastEq : ((Schema.readRow o (dynamic .elf64)
      (elected.offset.val+(payload.rows.length+1)*16)).run source).value = .ok last := g.next
    simp only [SharedLoadGeometry.attach_ok _ lastEq]
    have hit := pick_some (f:=fun n =>
      if good : SingleSourcePlacedText.Resources n source o h payload elected text last then
        if checked : extra (writes payload elected text n) then
          some (Plan.mk n o h ps payload elected last hh hp hd ho good checked) else none
      else none) (tail:=payload.pool.size-(text.val.length+1))
      (show idx<payload.pool.size by have := g.room; omega)
      (show (if good : SingleSourcePlacedText.Resources idx source o h payload elected text last then
        if checked : extra (writes payload elected text idx) then
          some (Plan.mk idx o h ps payload elected last hh hp hd ho good checked) else none
        else none) = some (Plan.mk idx o h ps payload elected last hh hp hd ho g ok) by
          simp only [dite_eq_left g,dite_eq_left ok])
    split
    · rfl
    · rename_i nope
      rw [nope] at hit
      cases hit
  next => grind
end ElfDenotation.PlacedPoolChoice
