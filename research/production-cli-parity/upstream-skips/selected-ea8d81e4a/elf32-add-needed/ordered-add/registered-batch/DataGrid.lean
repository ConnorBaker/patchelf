import Patchelf.Main
#eval show IO Unit from do
  let some inputs ← IO.getEnv "BATCH_ADD_INPUTS" | throw (IO.userError "missing inputs")
  let some dest ← IO.getEnv "BATCH_ADD_OUTPUTS" | throw (IO.userError "missing outputs")
  for fixture in ["ordinary","large","duplicate","client","stripped"] do
    for (label,names) in [("one",["libfoo.so"]),("pair",["libfoo.so","libbar.so"]),("reverse",["libbar.so","libfoo.so"]),("repeated",["libfoo.so","libbar.so","libfoo.so"]),("same",["libfoo.so","libfoo.so"])] do
      let out := dest++"/"++fixture++"-"++label
      IO.FS.writeFile out "sentinel"
      let code ← _root_.main ((names.flatMap fun n => ["--add-needed",n]) ++ ["--output",out,inputs++"/"++fixture])
      IO.println s!"{fixture} {label} {code}"
