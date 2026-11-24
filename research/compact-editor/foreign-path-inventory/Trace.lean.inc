open Editor Editor.Dynamic
def verdict (x : Except String α) : String :=
  match x with
  | .error e => e
  | .ok _ => "ok"

def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    let .ok ((_,ps),(_,ss)) := Header.readDirectory src | throw (IO.userError "directory")
    let v := image src
    let objects := objectWindows ss src ⟨0,2^64⟩ none
    let worlds := sourcePages ps none
    let rel := v >>= (·.relocationReads src worlds true)
    let operands := v >>= (·.operands src)
    IO.println s!"{f}\t{verdict objects}\t{verdict v}\t{verdict rel}\t{verdict operands}\t{worlds}"
