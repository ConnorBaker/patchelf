import Editor.Dynamic
open Editor.Dynamic
def main (args : List String) : IO Unit := do
  let [input,dest,name] := args | throw (IO.userError "SRC DST PATH")
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile dest
  let req := setSearchPath false name.toUTF8
  let before ← IO.ofExcept (observe src)
  let after ← IO.ofExcept (observe out)
  let windows ← IO.ofExcept (pathWindows src out req)
  IO.println s!"all role readings agree {before.map req == after}"
  for (expected,old,fresh) in windows do
    IO.println s!"old file reading {old == expected}, at original index in active pool {fresh == expected}"
