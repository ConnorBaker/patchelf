import ElfTheory.CachedReplacement

namespace NoteProjection
open Editor.Header Editor.ResolutionNote

/-- Interpret each selected record using its relative aligned frame and its descriptor.
    The cursor may pass EOF in the trailing padding of the final frame. -/
def scanWith (f : Format) (bytes : ByteArray) (alignment : Nat)
    (project : Area → Area → α) (namedHead := false) : List α × Nat := Id.run do
  let mut i := 0
  let mut records := []
  let a := max 4 alignment
  if a &&& (a-1) != 0 then return ([],0)
  for _ in [:bytes.size/12] do
    if i+12 > bytes.size then break
    let n := (f.read bytes i 4).toOption.getD 0
    let d := (f.read bytes (i+4) 4).toOption.getD 0
    let start := i+aligned (12+n) a
    if start+d > bytes.size then break
    let width := aligned (start-i+d) a
    if namedHead || ((f.read bytes (i+8) 4).toOption == some noteType && bytes.extract (i+12) (i+12+n) == owner) then
      records := project ⟨i,width⟩ ⟨start,d⟩ :: records
    i := i+width
    if namedHead then break
  return (records.reverse,i)

/-- Includes every malformed-input return, first-record stop and final cursor. -/
theorem scan_eq (f : Format) (bytes : ByteArray) (a : Nat) (named : Bool) :
    scan f bytes a named = scanWith f bytes a (fun _ desc => desc.bytes bytes) named := rfl


private def projectStep (g : α → β) : ForInStep α → ForInStep β
  | .done x => .done (g x)
  | .yield x => .yield (g x)

private theorem projectLoop (xs : List ι) (f : ι → α → Id (ForInStep α)) (k : ι → β → Id (ForInStep β))
    (g : α → β) (s : α) (step : ∀ i v, k i (g v) = projectStep g (f i v)) :
    forIn xs (g s) k = g (forIn (m := Id) xs s f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons,List.forIn_cons,step]
    cases f i s with
    | done x => rfl
    | yield x => exact ih x

private theorem finished (g : α → β) (s : Nat × List α) (t : Nat × List β)
    (h : t = (s.1,s.2.map g)) : (s.2.reverse.map g,s.1) = (t.2.reverse,t.1) := by
  simp [h]

theorem scan_map (f : Format) (b : ByteArray) (a : Nat) (project : Area → Area → α) (g : α → β) (named : Bool) :
    Prod.map (List.map g) id (scanWith f b a project named) =
      scanWith f b a (fun frame desc => g (project frame desc)) named := by
  simp only [scanWith,Std.Legacy.Range.forIn_eq_forIn_range']
  split
  · rfl
  · apply finished
    apply projectLoop (s := (0,[])) (g := fun s : Nat × List α => (s.1,s.2.map g))
    intro i s
    dsimp
    repeat' split <;> try rfl
/-- The physical tail can end after a descriptor and before its padding. -/
example (f : Format) :
    let b := (encode f ⟨#[65,66]⟩).extract 0 22
    scanWith f b 4 (fun frame desc => (frame.stop,desc.stop)) = ([(24,22)],24) := by
  obtain ⟨w,be⟩ := f
  cases w <;> cases be <;> decide +kernel

/-- Same canonical named bytes, aligned differently for the segment's consumer. -/
private def checkDedicated (dir : System.FilePath) : IO Unit := do
  for alignment in [4,8] do
    let src ← IO.FS.readBinFile (dir / s!"canonical-align-{alignment}.so")
    let v ← IO.ofExcept (inspect src)
    let some (some desc) := v.named | throw (IO.userError "missing named cache")
    let expected := if alignment == 4 then [desc] else []
    let (out,_) ← IO.ofExcept (eraseWith (ElfTheory.CachedReplacement.storage src) src)
    unless v.runtime == expected && (← IO.ofExcept (inspect out)) == (⟨none,[]⟩ : Views) do
      throw (IO.userError "unexpected source or erased note interpretation")

end NoteProjection

#eval (do
  if let some dir ← IO.getEnv "ELF_DEDICATED_NOTES" then NoteProjection.checkDedicated dir : IO Unit)
