import NixFixup
open Editor NixFixup
#eval show IO Unit from do
  let manifest ← IO.FS.readFile (← IO.getEnv "NIX_FIXUP_CASES").get!
  for (line, i) in manifest.trimAscii.toString.splitOn "\n" |>.zipIdx do
    let [source, destination] := line.splitOn "\t" | throw (IO.userError "invalid corpus manifest")
    let src ← IO.FS.readBinFile source
    let out ← IO.FS.readBinFile destination
    let mut hits : List ByteArray := []
    let mut reads := 0
    let pureMatch := match Dynamic.pathNames? src with
      | .ok (some [(1,dep),(29,path)]) | .ok (some [(29,path),(1,dep)]) => some (dep,path)
      | _ => none
    if let some (dep,old) := pureMatch then
      for dir in SearchPath.components old true do
        if dir[0]? == some 47 then
          let full := dir.push 47 ++ dep
          reads := reads+1
          if ← SearchPath.provider src full then hits := [full]; break
    match fromOriginal src (fun path => hits.contains path) with
    | .ok certificate =>
      unless certificate.output == out do throw (IO.userError s!"{i}: source construction disagrees with hook")
      IO.println s!"{i}\taccepted\t{reads}"
    | .error why => IO.println s!"{i}\t{why}\t{reads}"
