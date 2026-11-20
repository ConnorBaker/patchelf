import RunpathChoice
open ElfDenotation ElfDenotation.Growth ElfDenotation.LocalRoles
def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "fixture root")
  let text := "libc.so.6".toUTF8.data.toList
  for tag in [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff] do
    for label in ["name","outside"] do
      let read := fun path => do
        let b ← IO.FS.readBinFile (root ++ "/" ++ toString tag ++ "-" ++ label ++ "/" ++ path)
        return (RunpathChoice.references (Buffer.ofByteArray b)).map fun rs => rs.map fun (t,s) => (t,s.val)
      let src ← read "source"
      let dst ← read "candidate-set"
      match src,dst with
      | .ok xs,.ok ys =>
        unless label == "name" && xs.contains (tag,"libapt-private.so.0.0".toUTF8.data.toList) && ys == xs ++ [(29,text)] do
          throw (IO.userError "ordered references or selected tag differed")
        IO.println s!"{tag} source reference and appended RUNPATH retained in output"
      | .error a,.error b =>
        unless label == "outside" && a == b do throw (IO.userError "unexpected errors")
        IO.println s!"{tag} four-tag command succeeded, nine-tag source/output both refused: {a}"
      | _,_ => throw (IO.userError "reader status changed")
