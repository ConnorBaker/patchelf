import FreshCommand
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research FreshSoname SonameVerdef ProductionInsertion

def checkFreshCommands : IO Unit := do
  let some path ← IO.getEnv "SONAME_CASES" | throw (IO.userError "missing case table")
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let [name,kind,file,word,output] := line.splitOn "\t" | throw (IO.userError "expected five tab-separated fields")
    let src ← IO.FS.readBinFile file
    let text := word.toUTF8
    match readPublishing src text with
    | .error reason =>
      unless kind == "refuse" do throw (IO.userError s!"{name}: {reason}")
      IO.println s!"{name} refused {reason}"
    | .ok c =>
      unless kind == "accept" do throw (IO.userError s!"{name}: unexpectedly admitted")
      let dst ← IO.FS.readBinFile output
      let computed ← IO.ofExcept (setClassSoname src text 4096 false)
      let v ← IO.ofExcept (view dst)
      let roles ← IO.ofExcept (v.stringRoles dst)
      let linked ← IO.ofExcept (Linked.observe dst)
      let runtime ← IO.ofExcept (Runtime.observe c.family.versions.extent dst)
      let original := c.family.versions.seen
      let expected := sonameRequest c.family.operation.a.refs text
      unless computed == dst && roles == [expected,expected] &&
          linked.rows == original.rows && linked.names == original.names &&
          runtime == (original.rows,original.names) do throw (IO.userError s!"{name}: reopened observation mismatch")
      discard <| IO.ofExcept (retainRuntimeRelocations src dst)
      IO.println s!"{name} admitted and reopened {dst.size} bytes, {linked.rows.size} version bytes, {linked.names.size} names"

#eval checkFreshCommands
