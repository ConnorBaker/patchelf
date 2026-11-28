import ElfTheory.FixedDebugProof
open ElfTheory FixedDebug

/-- Pass one pre-edit original and either the expected output file or "-" for refusal. -/
def main (args : List String) : IO Unit := do
  let [input,dest] := args | throw (IO.userError "expected original and output or -")
  let src ← IO.FS.readBinFile input
  let some o := Removal.original? src true | throw (IO.userError "unreadable source")
  match h : numeric src with
  | .error e => throw (IO.userError e)
  | .ok tape =>
    if missing : o.rows.any (·.1 == 21) = false then
      if agrees : tape = o.rows then
        match p : retained? o with
        | none => pure ()
        | some areas =>
          if paid : granted o areas then
            have _ := from_source o (h.trans (congrArg Except.ok agrees)) missing p paid
            have _ := captures o paid
            if dest == "-" || output o != (← IO.FS.readBinFile dest) then throw (IO.userError "source prediction differs")
            return
  if dest != "-" then throw (IO.userError "original lacks fixed placement")
