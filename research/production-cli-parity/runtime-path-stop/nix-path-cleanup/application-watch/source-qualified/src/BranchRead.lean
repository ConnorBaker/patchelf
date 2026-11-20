import JointChoice
import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView Patchelf.Research.Apps Patchelf.Research.JointWatch

def main (args : List String) : IO Unit := do
  let [file,a,n] := args | throw (IO.userError "INPUT VA WIDTH")
  let src ← IO.FS.readBinFile file
  let some addr := a.toNat? | throw (IO.userError "bad VA")
  let some width := n.toNat? | throw (IO.userError "bad width")
  let qs : Request := [⟨addr,width⟩]
  let text := "$ORIGIN/new".toUTF8
  let opts : Patchelf.CLI.FlagArgs := {values := [("--set-rpath",.inr text)]}
  let candidate ← try pure (.ok (← Patchelf.CLI.ordinaryPathOutput opts {} src true))
    catch e => pure (.error e.toString)
  let before ← IO.ofExcept (readWatch src qs)
  match h : pathNameSource src with
  | .ok (some s) =>
    match preferred src qs before s text false (fun _ => candidate) with
    | .ok _ => IO.println "identity or ordinary accepted"
    | .error e =>
      IO.println s!"preferred refused: {e}"
      let q ← IO.ofExcept (qualify src s h qs text false)
      IO.println s!"certified stored realization: {q.val.1.cleanup.length} cleanup assignments"
  | _ => throw (IO.userError "missing source roles")
