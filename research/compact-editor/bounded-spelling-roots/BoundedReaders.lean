import ElfTheory.NeededPool
import ElfTheory.VersionOwners
import Editor.Window

open ElfTheory ElfTheory.NeededRead Editor.Header

def oldName (r : Ref) (src : ByteArray) : Option ByteArray :=
  (Word.readAt src r.word.pos r.word.len).bind (Indirect.spelling (r.pool.bytes src))
def oldNameV (r : Ref) (v : View) : Option ByteArray := do
  guard (r.word.stop ≤ v.size)
  Indirect.spelling (v.area r.pool) (Word.valueAt (viewByte v) r.word.pos r.word.len)

def oldObs (src : ByteArray) := do
  (← VersionOwners.route src).refs.mapM fun r => (oldName r src).map (r.role,·)
def oldObsV (v : View) := do
  (← VersionOwners.routeView v).refs.mapM fun r => (oldNameV r v).map (r.role,·)

theorem oldNameV_eq (r : Ref) (v : View) : oldNameV r v = r.nameView v := by
  unfold oldNameV Ref.nameView indexedName viewWord
  by_cases h : r.word.pos+r.word.len ≤ v.size <;> simp [Area.stop,h,guard]

example (r : Ref) (b : ByteArray) : oldName r b = r.name b := rfl
example (b : ByteArray) : oldObs b = VersionOwners.observe b := rfl

theorem oldObsV_eq (v : View) : oldObsV v = VersionOwners.observeView v := by
  unfold oldObsV VersionOwners.observeView VersionOwners.observeWith
  congr 1
  funext l
  apply congrArg (fun read => l.refs.mapM read)
  funext r
  exact congrArg (fun name => Option.map (r.role,·) name) (oldNameV_eq r v)

@[noinline] def oldDouble (b : ByteArray) := do
  let l ← VersionOwners.route b
  let xs ← oldObs b
  return xs ++ (if l.refs.isEmpty then xs else [])

@[noinline] def newDouble (b : ByteArray) := do
  let l ← VersionOwners.route b
  let xs ← VersionOwners.observeWith (some l) (·.name b)
  return xs ++ (if l.refs.isEmpty then xs else [])

@[noinline] def oldDoubleV (v : View) := do
  let l ← VersionOwners.routeView v
  let xs ← oldObsV v
  return xs ++ (if l.refs.isEmpty then xs else [])

@[noinline] def newDoubleV (v : View) := do
  let l ← VersionOwners.routeView v
  let xs ← VersionOwners.observeWith (some l) (·.nameView v)
  return xs ++ (if l.refs.isEmpty then xs else [])

@[noinline] def benchRead (read : Ref → Option ByteArray) (rounds : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:rounds] do
    let got := read ⟨.owner,⟨0,16⟩,⟨(i%2)*4,8⟩⟩
    n := n + (got.map (·.size+1)).getD 0
  return n

@[noinline] def badRead (read : Ref → Option ByteArray) (poolSize rounds : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:rounds] do
    let got := read ⟨.owner,⟨0,poolSize⟩,⟨poolSize+i%2,8⟩⟩
    n := n + (got.map (·.size+1)).getD 0
  return n

@[noinline] def benchRole (read : Unit → Option (List VersionOwners.Observation)) (rounds : Nat) : IO Nat := do
  let mut n := 0
  for _ in [0:rounds] do
    let got := read ()
    n := n + (got.map (·.length)).getD 0
  return n

def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args[1]!
  let mode := args[0]!
  let n := args[2]!.toNat!
  let tiny := ByteArray.mk (Array.replicate (16+b.size%3) 0)
  let sv := View.schedule tiny [(10, ByteArray.mk #[0])]
  let largeV := View.schedule b [(0,b.extract 0 1)]
  let start ← IO.monoNanosNow
  let value ← match mode with
    | "old" => pure (benchRead (oldName · tiny) n)
    | "shared" => pure (benchRead (·.name tiny) n)
    | "throughView" => pure (benchRead (·.nameView (View.source tiny)) n)
    | "oldView" => pure (benchRead (oldNameV · sv) n)
    | "newView" => pure (benchRead (·.nameView sv) n)
    | "badOld" => pure (badRead (oldNameV · largeV) b.size n)
    | "badNew" => pure (badRead (·.nameView largeV) b.size n)
    | "oldDouble" => benchRole (fun _ => oldDouble b) n
    | "newDouble" => benchRole (fun _ => newDouble b) n
    | "oldDoubleV" => benchRole (fun _ => oldDoubleV largeV) n
    | "newDoubleV" => benchRole (fun _ => newDoubleV largeV) n
    | "oldFile" => benchRole (fun _ => oldObs b) n
    | "newFile" => benchRole (fun _ => VersionOwners.observe b) n
    | "oldStage" => benchRole (fun _ => oldObsV largeV) n
    | "newStage" => benchRole (fun _ => VersionOwners.observeView largeV) n
    | _ => pure 0
  IO.println s!"{mode} {value} {(← IO.monoNanosNow) - start}"

private def odd : View := ⟨4, fun i j =>
  if i == 0 && j == 2 then ⟨#[1,0]⟩ else if i == 2 && j == 4 then ⟨#[65,0]⟩ else ⟨#[0]⟩⟩
private def r : Ref := ⟨.owner,⟨2,2⟩,⟨0,2⟩⟩
#guard r.nameView odd == some (ByteArray.mk #[65])
#guard ({ r with word := ⟨4,1⟩ } : Ref).nameView odd == none
#guard Word.readAt (odd.area r.word) 0 2 == some 1
#guard Indirect.spelling (odd.area r.pool) 1 == some ByteArray.empty

example (v : View) : oldDoubleV v = newDoubleV v := by
  unfold oldDoubleV newDoubleV
  cases h : VersionOwners.routeView v <;> simp [h,oldObsV_eq,VersionOwners.observeView]

example (src : ByteArray) (layout : Layout) : namesAt src layout =
    (layout.slots.mapM fun p => (Word.read src p).bind (Indirect.spelling (layout.pool.bytes src))) := rfl

example (src : ByteArray) (pool : Area) (s : NeededPool.Slot) : NeededPool.readName src pool s =
    (Word.readAt src s.1 s.2).bind (Indirect.spelling (pool.bytes src)) := rfl
