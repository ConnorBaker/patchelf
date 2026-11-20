import JointChoice
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research Patchelf.Research.Apps Patchelf.Research.JointWatch

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected TSV")
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let id :: input :: text :: fields := line.splitOn "\t" | throw (IO.userError "invalid row")
    let qs ← fields.mapM fun item => do
      let [va,len] := item.splitOn "," | throw (IO.userError "bad span")
      let some v := va.toNat? | throw (IO.userError "bad VA")
      let some n := len.toNat? | throw (IO.userError "bad width")
      pure (Span.mk v n)
    let src ← IO.FS.readBinFile input
    let cfg : Patchelf.CLI.FlagArgs := { values := [("--set-rpath",.inr text.toUTF8)] }
    let normal : Except String ByteArray ← try pure (Except.ok (← Patchelf.CLI.ordinaryPathOutput cfg {} src true))
      catch e => pure (Except.error e.toString)
    let result : Except String String := match h : pathNameSource src with
      | .ok (some s) => do
        let before ← readWatch src qs
        if (preferred src qs before s text.toUTF8 false (fun _ => normal)).isOk then return "preferred"
        if (qualify src s h qs text.toUTF8 false).isOk then return "certified"
        return "fallback"
      | _ => .error "missing source"
    IO.println (id ++ "\t" ++ (match result with | .ok r => r | .error e => "acquisition: " ++ e))
