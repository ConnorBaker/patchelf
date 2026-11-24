import Terminal
open Editor.Dynamic
def main (args : List String) : IO Unit := do
  let [input,expected] := args | throw <| IO.userError "source expected"
  let src ← IO.FS.readBinFile input
  let rhs ← IO.FS.readBinFile expected
  let p := "/foo".toUTF8
  for (name,act) in [("head",prependNames src 29 [p] none false),("terminal",prependNames src 29 [p] none true),
                     ("ordinary setter branch",insertPath src 29 p none)] do
    match act with
    | .error e => IO.println s!"{name}: {e}"
    | .ok out => IO.println s!"{name} matches terminal bytes: {out == rhs}"
