import Slot
#eval show IO Unit from do
  let input ← IO.FS.readFile (← IO.getEnv "SET_CASES").get!
  for row in input.trimAscii.toString.splitOn "\n" do
    let [label,src,target,out] := row.splitOn "\t" | throw (IO.userError row)
    let bytes ← IO.FS.readBinFile src
    match Fit.qualify bytes target with
    | .error why => IO.println s!"{label}\tdeclined\t{why}"
    | .ok w =>
      unless out != "-" && w.val == (← IO.FS.readBinFile out) do throw (IO.userError label)
      IO.println s!"{label}\tqualified"
