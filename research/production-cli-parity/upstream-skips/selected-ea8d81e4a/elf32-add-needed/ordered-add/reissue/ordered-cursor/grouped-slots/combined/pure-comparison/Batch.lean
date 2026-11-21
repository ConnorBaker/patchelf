import Patchelf.Main
def trial (args : List String) : IO Unit := do
  let [dir,manifest] := args | throw (IO.userError "dir manifest")
  for line in (← IO.FS.readFile manifest).splitOn "\n" do
    if line.isEmpty then continue
    let file::key::args := line.splitOn "\t" | throw (IO.userError "bad input")
    IO.println s!"CASE {key}"
    let status ← main (args ++ ["--output",dir++"/"++key,file])
    IO.println s!"STATUS {status}"
def runBatch : IO Unit := do
  let some folder ← IO.getEnv "COMPARISON_OUTPUT" | throw (IO.userError "missing output directory")
  let some manifest ← IO.getEnv "COMPARISON_MANIFEST" | throw (IO.userError "missing manifest")
  trial [folder,manifest]
#eval runBatch
