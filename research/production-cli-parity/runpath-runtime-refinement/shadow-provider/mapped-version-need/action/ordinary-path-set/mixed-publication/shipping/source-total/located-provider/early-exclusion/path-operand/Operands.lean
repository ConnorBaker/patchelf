import OriginalCommand

private def requests := [
  ("single","$ORIGIN/a","a"), ("single","$ORIGIN/c","c"),
  ("single","$ORIGIN/c","a"), ("single","$ORIGIN/c","VER_2"),
  ("hold4","$ORIGIN","VER_2"), ("hold4","$ORIGIN/","VER_2"), ("hold4","$ORIGIN/a","VER_2"),
  ("hold4","$ORIGIN/b","VER_2"), ("single","$ORIGIN/a","VER_2")]

#eval show IO Unit from do
  for ((file,path,provider),i) in requests.zipIdx do
    let src ← IO.FS.readBinFile file
    let admission := match MixedStorage.fromOriginal src path.toUTF8 provider.toUTF8 with
      | .ok _ => "qualified" | .error msg => msg
    let out := s!"result-{i}"
    IO.FS.writeBinFile out "sentinel".toUTF8
    let code ← main ["--set-rpath",path,"--replace-needed","libchoice.so",provider,"--output",out,file]
    IO.println s!"{file} {path} {provider} | {admission} | {code}"
