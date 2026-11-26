import PathTransport
import OriginalFitting

open Editor.Header Editor.ResolutionNote ElfTheory

local instance : DecidableEq NoteState := fun a b => inferInstanceAs (Decidable (a = b))

/-- ADD from a nonempty old path cannot use the fixed slot of that spelling. -/
example {src old arg : ByteArray} (nonempty : old.isEmpty = false)
    (s : PathFitting.Slot src (Editor.SearchPath.append old arg)) (same : s.old = old) : False := by
  have fits := s.fits
  simp [Editor.SearchPath.append,nonempty,same] at fits
  omega

private def check (src name : ByteArray) : Option (ByteArray × Bool) := do
  let old ← Addition.agreedPath? src
  let ⟨m,read⟩ ← (OccurrenceErase.interpret src).attach
  let ⟨p,bound⟩ ← (ResidualFile.bind? src m).attach
  if h : old ≠ name ∧ p.room src ∧ ResidualFile.answer (p.claims src) (noteState src.size) = some (OccurrenceErase.residual m) then
    let mid := emit src p.writes
    guard (ResidualFile.erase? src == some mid)
    let out ← ResidualPath.set? src name
    guard (OccurrenceErase.remaining src == some (state out))
    if let some ticket := certificate? mid name false then
      let o ← Removal.original? src
      let predicted ← PathTransport.fitted? o name false read bound h.2
      guard (predicted.val == out)
      guard (ticket.val == out)
      return (out,true)
    return (out,false)
  else none

/-- A one-byte plan can change the path pool while keeping both directory roots.
    Compare an identical write at the same source address. -/
private def poolControl (src : ByteArray) (pos : Nat) : Option Bool := do
  let o ← Removal.original? src
  let byte ← src[pos]?
  for b in [byte,byte ^^^ 1] do
    let p : ResidualFile.Plan := ⟨[(pos,⟨#[b]⟩)],[]⟩
    if room : p.room src then
      let some (.ok g) := ResidualFile.answer (PathTransport.directoryClaims src o p) (Removal.roots src.size).run | none
      guard (g.named.file == o.root.named.file && g.strings == o.root.strings && g.linked == o.root.linked)
      guard ((PathTransport.receipt? o p room).isSome == (b == byte))
    else none
  return true

#eval show IO Unit from do
  let dir : System.FilePath := (← IO.getEnv "ELF_RESIDUAL_PATH").get!
  let input := (← IO.getEnv "ELF_PATH_INPUT").getD "edited.so"
  let name := "$ORIGIN/z".toUTF8
  let src ← IO.FS.readBinFile (dir / input)
  let output := dir / "relocated.so"
  if let some k ← IO.getEnv "ELF_PATH_KEEP" then
    let some pos := k.toNat? | throw (IO.userError "invalid subscriber")
    unless poolControl src pos == some true do throw (IO.userError "pool resource control")
    let held := [Area.mk pos 1]
    let some mid := ResidualFile.erase? src held | throw (IO.userError "erasure veto")
    let some ordinary := Addition.setPath? mid name false | throw (IO.userError "path stage refused")
    unless src[pos]? = mid[pos]? do throw (IO.userError "erasure changed original byte")
    let some out := ResidualPath.set? src name false held | do
      unless src[pos]? != ordinary[pos]? do throw (IO.userError "unexpected refusal")
      throw (IO.userError "subscriber veto at second stage")
    IO.FS.writeBinFile output out
  else
    let some (out,cert) := check src name | do
      let m := OccurrenceErase.interpret src
      let mid := ResidualFile.erase? src
      let change := mid.bind (Addition.changesPath? · name false)
      let path := mid.bind (Addition.setPath? · name false)
      throw (IO.userError s!"cannot compose, read={m.isSome} erase={mid.isSome} change={change} path={path.isSome}")
    IO.FS.writeBinFile (dir / "path-erased.so") (ResidualFile.erase? src).get!
    IO.println s!"original fitting certificate {cert}"
    IO.FS.writeBinFile output out
