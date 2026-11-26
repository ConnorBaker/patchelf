import ResidualPath
import OriginalFitting

open Editor.Header Editor.ResolutionNote ElfTheory

local instance : DecidableEq NoteState := fun a b => inferInstanceAs (Decidable (a = b))

private def check (src name : ByteArray) : Option (ByteArray × Bool) := do
  let ⟨old,oldRead⟩ ← (Addition.agreedPath? src).attach
  let ⟨m,read⟩ ← (OccurrenceErase.interpret src).attach
  let ⟨p,bound⟩ ← (ResidualFile.bind? src m).attach
  if h : old ≠ name ∧ p.room src ∧ ResidualFile.answer (p.claims src) (noteState src.size) = some (OccurrenceErase.residual m) then
    let mid := emit src p.writes
    guard (ResidualFile.erase? src == some mid)
    let out ← ResidualPath.set? src name
    guard (OccurrenceErase.remaining src == some (state out))
    if let some ticket := certificate? mid name false then
      let some fit := Addition.direct? mid name false | none
      if changed : Addition.changesPath? mid name false = some true then
        let _ := ResidualPath.from_fitting oldRead h.1 read bound h.2 changed fit.property
        pure ()
      else none
      guard (ticket.val == out)
      return (out,true)
    return (out,false)
  else none

#eval show IO Unit from do
  let dir : System.FilePath := (← IO.getEnv "ELF_RESIDUAL_PATH").get!
  let input := (← IO.getEnv "ELF_PATH_INPUT").getD "edited.so"
  let name := "$ORIGIN/z".toUTF8
  let src ← IO.FS.readBinFile (dir / input)
  let output := dir / "relocated.so"
  if let some k ← IO.getEnv "ELF_PATH_KEEP" then
    let some pos := k.toNat? | throw (IO.userError "invalid subscriber")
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
