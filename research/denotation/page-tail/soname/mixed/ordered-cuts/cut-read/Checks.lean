import CutRead
open CutRead

def main (args : List String) : IO Unit := do
  let [source, output] := args | throw (IO.userError "expected original and accepted cut 7")
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile output
  let base := 0x198
  let rows := (Array.range 10).map fun j => out.extract (base+16*j) (base+16*(j+1))
  let path := rows[7]!
  let keep := rows.eraseIdxIfInBounds 7
  for (pos,expected) in [(0x210,[7]),(0x1d2,[0,1,2,4,5,6,7,8])] do
    let r := (pos-base)/16
    let lane := (pos-base)%16
    let test := fun v : Option ByteArray => v.bind (·[lane]?) == src[pos]?
    let reads := [(r,test)]
    let good := (List.range keep.size).filter (accepts keep path reads)
    unless good == expected && sparse keep path reads keep.size == good.head? do
      throw (IO.userError "feasible cut mismatch")
    IO.println s!"{pos} {good} sparse-first={good.head?}"
  for k in [:keep.size] do
    let actual := keep.insertIdxIfInBounds k path
    for pos in [:161] do
      let j := pos/16
      let lane := pos%16
      unless ((atCut keep path k j).bind (·[lane]?)) == (actual[j]?.bind (·[lane]?)) do
        throw (IO.userError "differing row byte")
