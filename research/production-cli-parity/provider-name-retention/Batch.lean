import Patchelf.Main
#eval show IO Unit from do
  let path ← IO.getEnv "PROVIDER_CASES"
  let data ← IO.FS.readFile path.get!
  for line in data.trimAscii.toString.splitOn "\n" do
    let label :: args := line.splitOn "\t" | throw (IO.userError "missing case")
    IO.println s!"BEGIN {label}"
    IO.println s!"END {label} {← main args}"
