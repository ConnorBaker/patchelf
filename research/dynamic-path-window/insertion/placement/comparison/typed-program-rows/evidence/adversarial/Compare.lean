import TypedGapInsertion
import CheckedGapInsertion
open ElfDenotation Growth Growth.FormatSpec NameOnly.RuntimeCore LocalRoles.RoleCore
private def runOne (label : String) (source : Buffer) (before : DirectBoundary.Boundary source)
    (path : Text) (result : Except String Buffer) (out : String) : IO Unit := do
  match result with
  | .error e => IO.println s!"{label}:construct-error:{e}"
  | .ok target =>
    IO.FS.writeBinFile out target.toByteArray
    IO.println s!"{label}:construct-ok:{target.size}"
    match DirectBoundary.readBoundary target with
    | .error e => IO.println s!"{label}:target-error:{e}"
    | .ok after =>
      match InsertionContext.watch source before with
      | .error e => IO.println s!"{label}:watch-error:{e}"
      | .ok watch =>
        match CheckedGapInsertion.certify before after (some (.runpath,path)) watch with
        | .error e => IO.println s!"{label}:certify-error:{e}"
        | .ok _ => IO.println s!"{label}:certify-ok"
def main (args : List String) : IO Unit := do
  let [input,scalarOut,typedOut,text] := args | throw (IO.userError "INPUT SCALAROUT TYPEDOUT TEXT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match DirectBoundary.readBoundary source with
  | .error e => IO.println s!"source-error:{e}"
  | .ok before =>
    IO.println "source-ok"
    let bytes := text.toUTF8.data.toList
    if h : ∀ b ∈ bytes, b ≠ 0 then
      let path : Text := ⟨bytes,h⟩
      runOne "scalar" source before path (GapInsertion.constructWithReuse true source before .runpath path) scalarOut
      runOne "typed" source before path (TypedGapInsertion.constructWithReuse true source before .runpath path) typedOut
    else throw (IO.userError "NUL")
