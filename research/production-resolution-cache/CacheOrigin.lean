import OccurrenceErase
import Editor.ResolutionErase
open Editor.Header Editor.ResolutionNote

/-- A deterministic partial operation on note values cannot distinguish these domain points. -/
theorem incompatibleResiduals {a b ra rb : ByteArray} (same : state a = state b)
    (different : state ra ≠ state rb) :
    ¬ ∃ erase : NoteState → Option NoteState, erase (state a) = some (state ra) ∧
      erase (state b) = some (state rb) := by
  rintro ⟨erase,ha,hb⟩
  exact different (Option.some.inj (ha.symm.trans ((congrArg erase same).trans hb)))

def certificate (a b ra rb : ByteArray) :
    Option (PLift (¬ ∃ erase : NoteState → Option NoteState, erase (state a) = some (state ra) ∧
      erase (state b) = some (state rb))) :=
  letI : DecidableEq NoteState := fun a b => inferInstanceAs (Decidable (a = b))
  if h : state a = state b ∧ state ra ≠ state rb then some ⟨incompatibleResiduals h.1 h.2⟩ else none

def check (dir : System.FilePath) : IO Unit := do
  let file := fun (s : String) => IO.FS.readBinFile (dir / (s ++ ".so"))
  let a ← file "front"
  let b ← file "back"
  let ra ← file "front-erased"
  let rb ← file "back-erased"
  let some ⟨some (some desc),[active]⟩ := (state a).1 | throw (IO.userError "expected named/mapped descriptor")
  let some (ss,[u,v]) := (state a).2 | throw (IO.userError "expected two carriers")
  let f := format a
  let packet := encode f desc
  let strip (s : ByteArray) := s.extract 0 (s.size-packet.size)
  let kept := (strip u.1, u.2.map (Option.map strip))
  let residual := fun ps => (some (Views.mk none []),some (ss.erase packet,ps))
  let framed := u.1
  unless (certificate a b ra rb).isSome && desc == active && u == v &&
      u.2 == List.replicate pageSizes.length (some framed) &&
      framed.size == 160 && (f.read framed 24 4).toOption == some 4 &&
      (f.read framed 28 4).toOption == some 120 && framed.extract 56 160 == packet &&
      (framed.extract 40 160).extract 16 120 == packet &&
      scan f framed 4 == ([desc],framed.size) && scan f framed 8 == ([],framed.size) &&
      state ra == residual [kept,v] && state rb == residual [u,kept] do
    throw (IO.userError "source states, selected records or residuals disagreed")
  IO.println s!"equal note states; ordered erased file lengths {[kept.1.size,v.1.size]} and {[u.1.size,kept.1.size]}"
  let published ← file "edited"
  unless OccurrenceErase.namedRoots published == some true do
    throw (IO.userError "independent named roots")
  unless OccurrenceErase.nominalOnly (← file "with-empty") == some true do
    throw (IO.userError "file-only carrier needs a nominal election")
  let roles := OccurrenceErase.interpret published
  unless roles == OccurrenceErase.interpret (← file "split") &&
      roles == OccurrenceErase.interpret (← file "detached") &&
      OccurrenceErase.interpret a != OccurrenceErase.interpret b do
    throw (IO.userError "distinct elections and independent named storage")
  for label in ["front","back","edited","split","detached","with-empty"] do
    let input ← file label
    let out ← file (label ++ "-erased")
    let some residual := OccurrenceErase.remaining input | throw (IO.userError s!"no residual for {label}")
    let some (_,segments) := residual.2 | throw (IO.userError s!"no carrier reading for {label}")
    unless residual == state out do throw (IO.userError s!"computed residual differs on {label}")
    if label == "with-empty" && !(segments.any (·.1.isEmpty)) then
      throw (IO.userError "dropped an original empty carrier")
    if label == "edited" then
      let alt := state (← file "kept-slot-erased")
      let some (_,allSlots) := alt.2 | throw (IO.userError "alternative carrier reading failed")
      let some (_,before) := (state input).2 | throw (IO.userError "original carrier reading failed")
      unless alt.1 == residual.1 && allSlots.length == before.length &&
          ((alt == residual) == (segments.length == allSlots.length)) do
        throw (IO.userError "keeping the original carrier should preserve its ordinal")
      IO.println s!"retaining the elected slot gives {allSlots.map (ByteArray.size ·.1)}"
    IO.println s!"{label}: computed foreign segment lengths {segments.map (ByteArray.size ·.1)}"

#eval (do
  if let some dir ← IO.getEnv "ELF_CONTRIBUTION" then check dir : IO Unit)
