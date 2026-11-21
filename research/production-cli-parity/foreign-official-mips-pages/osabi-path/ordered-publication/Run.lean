import Patchelf.Main
def test : IO Unit := do
 let some file ← IO.getEnv "PROBE_ARGV" | throw (IO.userError "missing arguments")
 let argv := (← IO.FS.readFile file).splitOn "\t"
 IO.println s!"STATUS {← _root_.main argv}"
#eval test
