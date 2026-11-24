import Editor.RelativePrefix
def main (args : List String) : IO Unit := do
  let [mode,source,dest] := args | throw (IO.userError "mode source destination")
  let input ← IO.FS.readBinFile source
  IO.FS.writeBinFile dest (← IO.ofExcept (Editor.RelativePrefix.prepare input (mode == "ignore-version")))
