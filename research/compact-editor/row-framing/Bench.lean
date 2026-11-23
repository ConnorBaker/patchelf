import Change
open Editor
def main (args : List String) : IO Unit := do
  let [name,count] := args | throw (IO.userError "expected file and repetition count")
  let src ← IO.FS.readBinFile name
  let start ← IO.monoNanosNow
  let mut bytes := 0
  for i in [:count.toNat!] do
    let arg := if i % 2 == 0 then "/bin/x" else "/bin/yy"
    bytes := bytes+(← IO.ofExcept (Source.shorter src arg.toUTF8)).1.size
  let stop ← IO.monoNanosNow
  IO.println s!"{bytes} {stop-start}"
