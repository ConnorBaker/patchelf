import Patchelf.Main
#eval show IO Unit from do
  let exe := (← IO.getEnv "CASES").get!
  for line in (← IO.FS.readFile exe).splitOn "\n" do
    if line.isEmpty then continue
    let name::file::out::args := line.splitOn "|" | throw <| IO.userError line
    IO.println s!"{name} BEGIN"
    let rc ← main (args ++ ["--output",out,file])
    IO.println s!"{name} RC {rc}"
