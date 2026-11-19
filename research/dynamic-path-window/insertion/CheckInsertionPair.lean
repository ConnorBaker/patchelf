import CheckedGapInsertion
open ElfDenotation Growth LocalRoles RoleCore DirectBoundary

def main (args : List String) : IO Unit := do
  let (input,candidate,text) ← match args with
    | [input,candidate] => pure (input,candidate,"/example")
    | [input,candidate,text] => pure (input,candidate,text)
    | _ => throw (IO.userError "INPUT CANDIDATE [RUNPATH]")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let dst := Buffer.ofByteArray (← IO.FS.readBinFile candidate)
  let bytes := text.toUTF8.data.toList
  let path : Text ← if h : ∀ b ∈ bytes, b ≠ 0 then pure ⟨bytes,h⟩
                    else throw (IO.userError "path contains NUL")
  let check : Except String Unit := do
    let before ← readBoundary src
    let after ← readBoundary dst
    let elected ← InsertionContext.watch src before
    let _ ← CheckedGapInsertion.certify before after (some (.runpath,path)) elected
    return ()
  match check with
  | .ok _ => IO.println "certified"
  | .error e => throw (IO.userError e)
