import StackSource
open Editor Header Stack

/-- Evaluate the independent original hypotheses of from_original, then check
    the ordinary set and its first/last readers on the very same input. -/
def check (src : ByteArray) (want : Bool) : Except String (List Nat × Option Nat) := do
  let (f,rs) ← layout (src.extract 0 64) src.size
  unless (withTag src f rs 0x6474e551).isEmpty do throw "already marked"
  let (p,s) ← readDirectory src
  let held := receipts src p s
  let unused := withTag src f rs 0
  unless (64 ≤ src.size && rs.all (fun r => r+f.stride true ≤ src.size) &&
    unused.all (fun b => !vacant src f b || (rs.count b == 1 && preserves src (frame src rs b) (assignment f b want)))) do throw "invalid original geometry"
  let allowed := unused.filter (fun b => vacant src f b && preserves src held (assignment f b want))
  let actual := set src want
  let some b := allowed.head? | if actual.isOk then throw "unexpected admission" else return (allowed,none)
  let out ← actual
  let (g,qs) ← layout (out.extract 0 64) out.size
  unless out == emit src (assignment f b want) && withTag out g qs 0x6474e551 == [b] && (← read out) == some want &&
    held.all (fun a => a.stop > src.size || a.bytes out == a.bytes src) do throw "publication"
  return (allowed,some b)

def main (args : List String) : IO Unit := do
  for file in args do
    let bytes ← IO.FS.readBinFile file
    for want in [true,false] do
      IO.println s!"{file} {want} {repr (← IO.ofExcept (check bytes want))}"
