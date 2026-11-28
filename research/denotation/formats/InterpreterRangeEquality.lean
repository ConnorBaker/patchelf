import JointRepeat

/- Previous definitions from the seven-patch extended-interpreter trial, with only the
    compared declarations renamed. All the consumer checks remain the product definitions. -/
namespace InterpreterRangeEquality
open HeaderRoles JointGrowth ElfTheory Editor Editor.Header

def oldScan (offer : Nat → Option α) : Nat → Nat → Option α
  | 0, _ => none
  | left+1, i => (offer i).orElse fun _ => oldScan offer left (i+1)

def oldChoose (t : Task) (src : ByteArray) : Option Writes := do
  let some (p,name,oldPos) := t.pointer | t.offer src 0 0
  let loads := t.ps.toList.filter (fun l => l.kind == 1 && l.info &&& 4 != 0)
  let atPos := fun (l : Entry) i => t.offer src i (l.va+(i-l.file.pos))
  let nominal := fun (l : Entry) => if l.file.covers ⟨p.file.pos,name.size+1⟩ then atPos l p.file.pos else none
  let search := fun (l : Entry) => oldScan (fun i => if src[i]? == some (name[0]?.getD 0) then atPos l i else none)
    l.file.len l.file.pos
  (t.offer src oldPos p.va).orElse fun _ => (loads.findSome? nominal).orElse fun _ => loads.findSome? search

def oldHeaderEdit (src : ByteArray) (interp : Option ByteArray) (bit : Option Bool) : Option ByteArray :=
  let run := fun nominal growth => do
    let t ← prepare src interp bit nominal growth
    return emit src (← oldChoose t src)
  ([false,true].findSome? (run · none)).orElse fun _ => do
    let name ← interp
    (extensions src name).findSome? (run true <| some ·)

def oldFirst (old : Removal.Original src true) (t : HeaderRoles.Task) (wire path : ByteArray)
    (whereAt : Origin) : Option ByteArray := do
  let ws ← t.offer src whereAt.1 whereAt.2
  let mid := emit src ws
  let (o,pool) ← FirstPath.original? mid path
  guard (sameSource old o)
  let area : Area := ⟨whereAt.2,wire.size+1⟩
  [false,true].findSome? fun inFile => (List.range o.root.programs.size).findSome? fun i => do
    let r ← FirstPath.candidate? o pool path [area] i inFile
    guard (license old ws r.val)
    return r.val.output

def oldEdit (src wire path : ByteArray) (bit : Option Bool) : Option ByteArray := do
  let (old,_) ← FirstPath.original? src path
  let t ← HeaderRoles.prepare src (some wire) bit
  (origins t).findSome? (oldFirst old t wire path)

def oldFixed (src wire path : ByteArray) (bit : Option Bool) : Option ByteArray := do
  let o ← Removal.original? src true
  guard (!(NeededRead.values o.rows 29).isEmpty)
  let mid ← oldHeaderEdit src (some wire) bit
  let f ← Removal.original? mid true
  guard (JointGrowth.sameSource o f &&
    Addition.changesPath? mid path false == some false)
  return mid

def oldRepeat (src wire path : ByteArray) (bit : Option Bool) :=
  (oldFixed src wire path bit).orElse fun _ => oldEdit src wire path bit

theorem scan_eq (f : Nat → Option α) (n start : Nat) :
    oldScan f n start = (start...(start+n)).iter.findSome? f := by
  rw [← Std.Iter.findSome?_toList, Std.Rco.toList_iter, ← List.range'_eq_toList_rco]
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [oldScan, List.range'_succ, List.findSome?_cons, ih]
    cases f start <;> rfl

theorem choose_eq (t : Task) (src : ByteArray) : oldChoose t src = t.choose src := by
  -- The previous product still has HeaderRoles.scan. Both builds use this proof.
  first
  | rcases h : t.pointer with _ | ⟨_,_,_⟩ <;> simp only [oldChoose,Task.choose,h,scan_eq] <;> rfl
  | have same (f : Nat → Option Writes) (n start : Nat) : oldScan f n start = HeaderRoles.scan f n start := by
      induction n generalizing start with
      | zero => rfl
      | succ n ih => rw [oldScan,HeaderRoles.scan,ih]
    rcases h : t.pointer with _ | ⟨_,_,_⟩ <;> simp only [oldChoose,Task.choose,h,same]

theorem headerEdit_eq (src : ByteArray) (interp : Option ByteArray) (bit : Option Bool) :
    oldHeaderEdit src interp bit = HeaderRoles.edit src interp bit := by
  simp only [oldHeaderEdit,HeaderRoles.edit,choose_eq]

theorem first_eq {src : ByteArray} (old : Removal.Original src true) (t : Task) (wire path : ByteArray) (a : Origin) :
    oldFirst old t wire path a = first old t wire path a := by
  simp only [oldFirst,first,List.range_eq_toList_rco,← Std.Rco.toList_iter,Std.Iter.findSome?_toList]

theorem edit_eq (src wire path : ByteArray) (bit : Option Bool) :
    oldEdit src wire path bit = JointGrowth.edit src wire path bit := by
  have eq : @oldFirst src = @first src := by
    funext o t w p a
    exact first_eq o t w p a
  simp only [oldEdit,JointGrowth.edit,eq]

theorem repeat_eq (src wire path : ByteArray) (bit : Option Bool) :
    oldRepeat src wire path bit = JointRepeat.edit src wire path bit := by
  simp only [oldRepeat,oldFixed,JointRepeat.edit,JointRepeat.fixed,headerEdit_eq,edit_eq]

#print axioms scan_eq
#print axioms choose_eq
#print axioms first_eq
#print axioms headerEdit_eq
#print axioms edit_eq
#print axioms repeat_eq

def differentHits (i : Nat) : Option Nat := if i == 3 then some 91 else if i == 7 then some 42 else none
example : (0...9).iter.findSome? differentHits = some 91 ∧
    (4...9).iter.findSome? differentHits = some 42 ∧
    (8...9).iter.findSome? differentHits = none ∧ (9...9).iter.findSome? differentHits = none := by
  rw [← scan_eq differentHits 9 0, ← scan_eq differentHits 5 4,
    ← scan_eq differentHits 1 8, ← scan_eq differentHits 0 9]
  decide +kernel

end InterpreterRangeEquality
