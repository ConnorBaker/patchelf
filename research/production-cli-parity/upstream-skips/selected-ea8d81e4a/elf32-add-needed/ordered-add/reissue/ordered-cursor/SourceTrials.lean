import SourceRemoval
#eval show IO Unit from do
  for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2","different","blocked","equal"] do
    let src ← IO.FS.readBinFile n
    for (act,name) in [("foo","libfoo.so"),("bar","libbar.so")] do
      if ← (System.FilePath.mk (n++"-"++act)).pathExists then
        let seen ← IO.FS.readBinFile (n++"-"++act)
        match CompiledDependencies.remove src [name.toUTF8] with
        | .error why => IO.println s!"{n} {act}: source refusal: {why}"
        | .ok out =>
          unless out.val == seen do throw <| IO.userError s!"{n} {act}: source bytes differ"
          IO.println s!"{n} {act}: {seen.size} bytes match"
