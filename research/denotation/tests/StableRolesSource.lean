import StableRoles


open ElfTheory Editor.Header NeededRead
deriving instance ReflBEq, LawfulBEq for Area

private abbrev Which := Role → ByteArray → Bool

private def holds (s : PathFitting.Slot src name) (pick : Which) (r : Ref) := do
  let i ← Word.readAt src r.word.pos r.word.len
  let old ← Indirect.spelling (r.pool.bytes src) i
  return if pick r.role old then decide (r.pool.pos+i = s.pos) else decide (Area.mk (r.pool.pos+i) (old.size+1) ∈ s.keep)

/-- One finite string slot for the original observations of this experiment. -/
private def selectedSlot (src name : ByteArray) (l : Layout) (pick : Which) : Option (PathFitting.Slot src name) := do
  let mut selected := none
  let mut keep := l.frame ++ l.refs.map (·.word)
  for r in l.refs do
    let i ← Word.readAt src r.word.pos r.word.len
    let old ← r.name src
    if pick r.role old then selected := some (r.pool,i)
    else keep := ⟨r.pool.pos+i,old.size+1⟩ :: keep
  let (pool,i) ← selected
  let ⟨old,before⟩ ← (Indirect.spelling (pool.bytes src) i).attach
  if h : name.size ≤ old.size ∧ 0 ∉ name.data ∧
      Editor.Header.preserves src keep [(pool.pos+i,Editor.StringPool.fillPath old name old.size)] then
    return ⟨pool,i,old,before,old.size,keep,by simp; omega,h.2.1,h.2.2⟩
  else none

private def certify (src name : ByteArray) (pick : Which) (s : PathFitting.Slot src name) :
    Option (PLift (∃ xs : List VersionOwners.Observation, VersionOwners.observe src = some xs ∧
      VersionOwners.observe (emit src s.writes) = some (xs.map fun (k,x) => (k,if pick k x then name else x)))) := do
  let ⟨l,elected⟩ ← (VersionOwners.route src).attach
  let ⟨xs,old⟩ ← (VersionOwners.observe src).attach
  if framed : l.frame.all (fun a => decide (a ∈ s.keep ∧ a.stop ≤ src.size)) = true then
    if all : l.refs.all (fun r => decide (r.word ∈ s.keep) && holds s pick r == some true) then
      return ⟨xs,old,StableRoles.reads s pick l elected old
        (fun a m => of_decide_eq_true (List.all_eq_true.mp framed a m)) (by
          intro r m
          have h := List.all_eq_true.mp all r m
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
          refine ⟨h.1,?_⟩
          intro i n hi hname
          by_cases hr : pick r.role n = true <;> simpa [holds,hi,hname,hr] using h.2)⟩
    else none
  else none

def main : List String → IO UInt32
  | [file,text] => do
    let src ← IO.FS.readBinFile file
    let some o := Removal.original? src | return 1
    let some s := PathFitting.acquire? src o 29 text.toUTF8 | return 1
    return if (certify src text.toUTF8 (fun k _ => k == .runpath) s).isSome then 0 else 1
  | [file,old,newName,output] => do
    let src ← IO.FS.readBinFile file
    let some l := VersionOwners.route src | return 1
    let pick : Which := fun k n => [.owner,.linkedOwner,.needed].contains k && n == old.toUTF8
    let some s := selectedSlot src newName.toUTF8 l pick | return 1
    unless (certify src newName.toUTF8 pick s).isSome do return 1
    IO.FS.writeBinFile output (emit src s.writes)
    return 0
  | _ => return 2
