import Patchelf.Main
#eval show IO Unit from do
  let some dir ← IO.getEnv "JOINED_ADD_REISSUE" | throw (IO.userError "missing input directory")
  for stem in ["ordinary","large","client","stripped"] do
    let first := dir++"/"++stem++"-one"
    for (key,name) in [("again","libfoo.so"),("then","libbar.so")] do
      let dest := dir++"/"++stem++"-"++key
      IO.FS.writeFile dest "sentinel"
      let status ← _root_.main ["--add-needed",name,"--output",dest,first]
      let output ← IO.FS.readBinFile dest
      IO.println s!"{stem} {key} {status} {output.size} sentinel={output=="sentinel".toUTF8}"
