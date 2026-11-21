import Patchelf.Main
#eval show IO Unit from do
  let tests : List (String × List String × String) := [("client",["libfoo.so"],"526e5c79d9b3511410c12f3b63df0ad65382bba7b5aef0b060b4fd0fc9678877"),
("client",["libfoo.so","libbar.so"],"9492cee0f04322ed001c849a1870bbb6153f9c67f0635c2adb6007077e984fff"),
("client",["libfoo.so","libbar.so","libfoo.so"],"9492cee0f04322ed001c849a1870bbb6153f9c67f0635c2adb6007077e984fff"),
("client",["libbar.so","libfoo.so"],"9492cee0f04322ed001c849a1870bbb6153f9c67f0635c2adb6007077e984fff"),
("client",["libfoo.so","libfoo.so"],"526e5c79d9b3511410c12f3b63df0ad65382bba7b5aef0b060b4fd0fc9678877"),
("duplicate",["libfoo.so"],"6e21558295a1d91888f193683aa226daf5e0e8ec648df86859e1249a1fb2874a"),
("duplicate",["libfoo.so","libbar.so"],"ab185378f279a694a48a9c15ea96c81ca3cf1f3077728f835f8fdee6f4d13606"),
("duplicate",["libfoo.so","libbar.so","libfoo.so"],"ab185378f279a694a48a9c15ea96c81ca3cf1f3077728f835f8fdee6f4d13606"),
("duplicate",["libbar.so","libfoo.so"],"ab185378f279a694a48a9c15ea96c81ca3cf1f3077728f835f8fdee6f4d13606"),
("duplicate",["libfoo.so","libfoo.so"],"6e21558295a1d91888f193683aa226daf5e0e8ec648df86859e1249a1fb2874a"),
("large",["libfoo.so"],"9149791d93f8eff202861791a2b219f4d6a599badc20c39e29953dad2b89effa"),
("large",["libfoo.so","libbar.so"],"e1e71640058a2357216abedff503534b850faa25497b94748f40a0525ee252d4"),
("large",["libfoo.so","libbar.so","libfoo.so"],"e1e71640058a2357216abedff503534b850faa25497b94748f40a0525ee252d4"),
("large",["libbar.so","libfoo.so"],"e1e71640058a2357216abedff503534b850faa25497b94748f40a0525ee252d4"),
("large",["libfoo.so","libfoo.so"],"9149791d93f8eff202861791a2b219f4d6a599badc20c39e29953dad2b89effa"),
("ordinary",["libfoo.so"],"90e8037d15caa0433cf1b677ef291848187207901b07e2672d44ff6a3d2e6c73"),
("ordinary",["libfoo.so","libbar.so"],"dcd0a2618484d6b80b1d89e1e6e9700ff68edb3f8b340e7e25239c975fdebb4e"),
("ordinary",["libfoo.so","libbar.so","libfoo.so"],"dcd0a2618484d6b80b1d89e1e6e9700ff68edb3f8b340e7e25239c975fdebb4e"),
("ordinary",["libbar.so","libfoo.so"],"dcd0a2618484d6b80b1d89e1e6e9700ff68edb3f8b340e7e25239c975fdebb4e"),
("ordinary",["libfoo.so","libfoo.so"],"90e8037d15caa0433cf1b677ef291848187207901b07e2672d44ff6a3d2e6c73"),
("stripped",["libfoo.so"],"edcfc6db53fd21e991a167c74f9dd5442008ea6307f17c7d9bb9750d7873e8a1"),
("stripped",["libfoo.so","libbar.so"],"91ecae86694cb44c81c0be26d78a161d1324b4ee1fba935751f105f80bb92db3"),
("stripped",["libfoo.so","libbar.so","libfoo.so"],"91ecae86694cb44c81c0be26d78a161d1324b4ee1fba935751f105f80bb92db3"),
("stripped",["libbar.so","libfoo.so"],"91ecae86694cb44c81c0be26d78a161d1324b4ee1fba935751f105f80bb92db3"),
("stripped",["libfoo.so","libfoo.so"],"edcfc6db53fd21e991a167c74f9dd5442008ea6307f17c7d9bb9750d7873e8a1")]
  for (stem, raw, sha) in tests do
    let path := "inputs/"++stem
    IO.FS.writeBinFile "published" "sentinel".toUTF8
    let rc ← _root_.main (raw.flatMap (fun n => ["--add-needed",n]) ++ ["--output","published",path])
    unless rc==0 && (← IO.FS.readBinFile "published")==(← IO.FS.readBinFile ("inputs/"++sha)) do
      throw (IO.userError s!"{stem} {raw}: mismatch")
  IO.println s!"{tests.length} exact normal Main outputs"
