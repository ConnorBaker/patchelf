import FileSource

def checkCases (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "case manifest path required")
  for line in (← IO.FS.readFile input).splitOn "\n" do
    if line.isEmpty then continue
    let [label,source,request,expected] := line.splitOn "\t" | throw (IO.userError "invalid case")
    match PathSource.construct (← IO.FS.readBinFile source) request with
    | none => IO.println (label ++ " outside")
    | some out =>
      unless out.val == (← IO.FS.readBinFile expected) do throw (IO.userError (label ++ " publication differs"))
      IO.println (label ++ " derived-matches-native")
#eval checkCases ["cases.tsv"]
