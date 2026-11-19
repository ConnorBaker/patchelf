import ReferencePath
open ElfDenotation Growth LocalRoles

def main (args : List String) : IO Unit := do
  let source :: request :: outputs := args | throw (IO.userError "SOURCE RUNPATH OUTPUT...")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile source)
  let bytes := request.toUTF8.data.toList
  if clean : ∀ b ∈ bytes, b ≠ 0 then
    -- The old full-coverage checker is an independent compatibility observation.
    let legacy (bytes : Buffer) : Except String (Option (List Nat)) := do
      let image ← DirectBoundary.readBoundary bytes
      SelectedHash.checkedGNU image.hash (fun _ _ _ => true) []
    let status (bytes : Buffer) := match legacy bytes with
      | .ok _ => "accepted"
      | .error err => err
    IO.println ("legacy-source\t" ++ status src)
    for path in outputs do
      let target := Buffer.ofByteArray (← IO.FS.readBinFile path)
      IO.println ("legacy-" ++ (System.FilePath.mk path).fileName.getD path ++ "\t" ++ status target)
      match ReferencePath.check src target .runpath ⟨bytes,clean⟩ with
      | .ok _ => IO.println (path ++ "\taccepted")
      | .error err => IO.println (path ++ "\t" ++ err)
  else throw (IO.userError "NUL in request")
