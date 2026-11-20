import Patchelf.CLI.Flags

namespace Patchelf.Research.NeededTrace
open Elf.ClassView CLI

/-- Successful names before the first row error, retaining the actual bytes. -/
def linesBeforeError : List (Except String ByteArray) → List ByteArray × Option String
  | [] => ([], none)
  | .error e :: _ => ([], some e)
  | .ok name :: rest => let (xs,e) := linesBeforeError rest; (name :: xs,e)

def observe (rows : Except String (Array (Except String ByteArray))) :=
  match rows with
  | .error e => ([], some e)
  | .ok xs => linesBeforeError xs.toList

def emit : List ByteArray → IO Unit → IO Unit
  | [], tail => tail
  | name :: rest, tail => do flagLine name; emit rest tail

def finish (error : Option String) : IO Unit :=
  match error with
  | none => pure ()
  | some e => throw (IO.userError e)

private def step (row : Except String ByteArray) (_ : Unit) : IO (ForInStep Unit) := do
  flagLine (← IO.ofExcept row)
  return .yield ()

private theorem bind_run {α β : Type} (x : IO α) (k : α → IO β) (w : Void IO.RealWorld) :
    (x >>= k) w = match x w with
      | .ok a next => k a next
      | .error e next => .error e next := by
  change EST.bind x k w = _
  unfold EST.bind
  cases x w <;> rfl

private theorem pure_run {α : Type} (x : α) (w : Void IO.RealWorld) :
    (pure x : IO α) w = .ok x w := rfl

private theorem rows_trace (xs : List (Except String ByteArray)) :
    (do let _ ← forIn xs () step; pure ()) =
      emit (linesBeforeError xs).1 (finish (linesBeforeError xs).2) := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    rw [List.forIn_cons]
    cases row with
    | error => rfl
    | ok name =>
      funext s
      cases h : flagLine name s with
      | error e s' => simp only [step, IO.ofExcept, emit, linesBeforeError, bind_run, pure_run, h]
      | ok u s' => simpa only [step, IO.ofExcept, emit, linesBeforeError, bind_run, pure_run, h] using congrFun ih s'

/-- Exact public IO action, including stdout failure at any write. -/
theorem printed (v : View) (bs : ByteArray) :
    printNeededLines v bs =
      emit (observe (v.printedNeeded bs)).1 (finish (observe (v.printedNeeded bs)).2) := by
  unfold printNeededLines
  cases h : v.printedNeeded bs with
  | error => rfl
  | ok xs =>
    have e := rows_trace xs.toList
    rw [Array.forIn_toList] at e
    exact e

theorem first_error (names : List ByteArray) (err : String) (later : List (Except String ByteArray)) :
    linesBeforeError (names.map Except.ok ++ .error err :: later) = (names, some err) := by
  induction names with
  | nil => rfl
  | cons name rest ih => simp [linesBeforeError, ih]

/-- The selected physical section and pool determine the observable prefix before IO. -/
theorem elected (v : View) (bs : ByteArray) (dyn strs : Section) (rows : Array (Nat × Nat))
    (d : v.section bs ".dynamic" = .ok dyn) (p : v.section bs ".dynstr" = .ok strs)
    (strFit : strs.file.within bs.size = true)
    (nul : (strs.file.bytes bs).data.back? = some 0) (dynFit : dyn.file.within bs.size = true)
    (aligned : dyn.file.pos % v.format.word = 0)
    (records : v.format.rows bs dyn.file false = .ok rows) :
    v.printedNeeded bs = .ok ((rows.filterMap fun (tag, off) =>
      if tag == 1 then some off else none).map fun off =>
        match (Elf.StringTable.mk (strs.file.bytes bs)).lookup off with
        | some name => .ok name
        | none => .error "string table index out of bounds") := by
  simp [View.printedNeeded, d, p, strFit, nul, dynFit, aligned, records, bind, Except.bind,
    pure, Except.pure]
  intro offset _
  cases (Elf.StringTable.mk (strs.file.bytes bs)).lookup offset <;> rfl

/-- Publication runs first. Its actual error suppresses the warning; a successful
    publication passes its resulting world to the warning stream. -/
theorem reported_after_publication (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src dst : ByteArray) (changed : (src != dst && (a.pathValue "--set-rpath").isSome) = true)
    (warning : keptUnnamedSymbol? src dst = some idx) (w : Void IO.RealWorld) :
    publishPathFile a opts path src dst w =
      match publishFlagFile a opts path src dst w with
      | .error e next => .error e next
      | .ok _ next => IO.eprintln
          s!"warning: symbol table entry refers to an unnamed section (index {idx}); section reference preserved" next := by
  unfold publishPathFile
  rw [bind_run]
  simp [changed, warning]
  cases publishFlagFile a opts path src dst w <;> rfl

/-- An IO exception escaping the complete flag runner came from attempting to
    write its diagnostic. A successful diagnostic write returns status 1. -/
theorem escaping_error (args : List String) (process : Bool) (w last : Void IO.RealWorld)
    (err : IO.Error) (failed : runFlags args process w = .error err last) :
    ∃ (original : IO.Error) (atReport : Void IO.RealWorld),
      IO.eprintln s!"patchelf: {original}" atReport = .error err last := by
  unfold runFlags at failed
  have right_pure (x : IO UInt32) : (x >>= fun r => pure r) = x := by
    funext s
    rw [bind_run]
    cases x s <;> rfl
  rw [right_pure] at failed
  change EST.tryCatch _ (fun (e : IO.Error) => (do IO.eprintln s!"patchelf: {e}"; return (1 : UInt32) : IO UInt32)) w = _ at failed
  unfold EST.tryCatch at failed
  split at failed
  next => contradiction
  next original atReport _ =>
    change (IO.eprintln s!"patchelf: {original}" >>= fun _ => pure (1 : UInt32)) atReport = _ at failed
    rw [bind_run] at failed
    cases h : IO.eprintln s!"patchelf: {original}" atReport with
    | error e s =>
      rw [h] at failed
      cases failed
      exact ⟨original, atReport, h⟩
    | ok _ s =>
      rw [h] at failed
      contradiction

end Patchelf.Research.NeededTrace
