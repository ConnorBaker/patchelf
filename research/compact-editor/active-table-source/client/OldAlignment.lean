import PngPackage
open Editor

#eval show IO Unit from do
  let src ← IO.FS.readBinFile "cached.so"
  let [z,g] := (← IO.FS.readFile "initialpath").trimAscii.toString.splitOn ":"
    | throw <| IO.userError "fixture RUNPATH"
  let present (p : ByteArray) := (p == z.toUTF8 ++ "/libz.so.1".toUTF8) ||
    (["libm.so.6","libc.so.6","ld-linux-aarch64.so.1"].any fun l => p == (g++"/"++l).toUTF8)
  for dir in [g,z] do
    if (CachedSource.png src dir present (fun _ => false) present).isSome then
      throw <| IO.userError "nine-row certificate accepted the changed stack alignment"
    IO.println s!"nine-row certificate declined {dir}"
