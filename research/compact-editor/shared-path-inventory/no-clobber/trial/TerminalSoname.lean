import Editor.Dynamic

open Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [input, dest] := args | throw (IO.userError "expected input and output")
  let src ← IO.FS.readBinFile input
  let some (29,idx) := (← IO.ofExcept (prefixWords src)).find? (·.1 == 29)
    | throw (IO.userError "fixture requires RUNPATH")
  unless (← IO.ofExcept (read src)).contains (29,"/old/search".toUTF8) do
    throw (IO.userError "fixture RUNPATH differs")
  let (s,t) ← IO.ofExcept (prefixSite src)
  let old ← IO.ofExcept (prefixWords src)
  let out ← IO.ofExcept (insertPrefix src t.2 s.table.2 s.entry old [(14,idx)] none (old.length-1))
  unless (← IO.ofExcept (soname out)) == some "/old/search".toUTF8 do throw (IO.userError "unexpected SONAME")
  IO.FS.writeBinFile dest out
