import Inclusion
open Editor
def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    for p in ["/bin/x","/bin/yy","/bin/zzzzzz"] do
      let a := Source.withRows false src p.toUTF8
      let b := Source.withRows true src p.toUTF8
      unless a.toOption.map (·.1) == b.toOption.map (·.1) do throw (IO.userError name)
      IO.println s!"{name} {p} {a.isOk} {b.isOk}"
