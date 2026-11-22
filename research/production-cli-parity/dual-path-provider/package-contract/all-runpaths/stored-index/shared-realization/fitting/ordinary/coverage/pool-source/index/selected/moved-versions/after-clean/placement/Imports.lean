import Lean.Elab.Import
def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "source path")
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    if (← input.getLine).isEmpty then break
    let (imports,_,messages) ← Lean.Elab.parseImports (← IO.FS.readFile source) source
    if messages.hasErrors then throw (IO.userError "invalid Lean module header")
    output.putStrLn (String.intercalate " " (imports.toList.map fun i => i.module.toString))
    output.flush
