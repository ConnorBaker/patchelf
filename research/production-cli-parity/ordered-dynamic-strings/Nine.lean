import RunpathChoice
open ElfDenotation ElfDenotation.Growth ElfDenotation.LocalRoles
def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "fixture root")
  for (dir,text) in [("apt-stored-libc.so.6","libc.so.6"),("bluetooth-stored-bc.so.6","bc.so.6"),("bluetooth-stored-libc.so.6","libc.so.6")] do
    let read := fun path => do
      let b ← IO.FS.readBinFile (root ++ "/" ++ dir ++ "/" ++ path)
      let rows ← IO.ofExcept (RunpathChoice.references (Buffer.ofByteArray b))
      return rows.map fun (t,s) => (t,s.val)
    let before ← read "source"
    let after ← read "candidate-set"
    unless after == before ++ [(29,text.toUTF8.data.toList)] do throw (IO.userError dir)
    IO.println s!"{dir} independently re-elected nine-tag references {before.map Prod.fst} -> {after.map Prod.fst}"
