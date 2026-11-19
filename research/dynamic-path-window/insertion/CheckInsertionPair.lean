import CheckedGapInsertion
open ElfDenotation Growth LocalRoles RoleCore DirectBoundary

def main (args : List String) : IO Unit := do
  let [input,candidate] := args | throw (IO.userError "INPUT CANDIDATE")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let dst := Buffer.ofByteArray (← IO.FS.readBinFile candidate)
  let path : Text := ⟨[47,101,120,97,109,112,108,101],by decide⟩
  let check : Except String Unit := do
    let before ← readBoundary src
    let after ← readBoundary dst
    let elected ← InsertionContext.watch src before
    let _ ← CheckedGapInsertion.certify before after (some (.runpath,path)) elected
    return ()
  match check with
  | .ok _ => IO.println "certified"
  | .error e => throw (IO.userError e)
