import HeaderOnly
open I386Image
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected upstream i386 executable")
  let src ← IO.FS.readBinFile file
  for (code,expected) in [(0,true),(3,true),(9,false)] do
    let r := headerRetained src code
    IO.println s!"header {code}: {r.isOk}"
    unless r.isOk==expected do throw (IO.userError "unexpected header qualification")
