import InsertionViews
open ElfDenotation Growth DirectBoundary InsertionViews
def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "SOURCE CANDIDATE")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let dst := Buffer.ofByteArray (← IO.FS.readBinFile output)
  let test : Except String (List String) := do
    let a ← readBoundary src
    let b ← readBoundary dst
    let old ← code src a.image
    let new ← code dst b.image
    let rows := min 3 b.image.programs.length
    let pages ← [4096,16384,65536].mapM fun page => do
      let (pa,x,oldCoherent) ← pageView src a.image page rows
      let (pb,y,newCoherent) ← pageView dst b.image page rows
      return s!"{page}: PHT {pa}/{pb}, equal RX {x == y}, first {rows} rows agree with RX {oldCoherent}/{newCoherent}"
    let ranges := old.map fun c => (c.address,c.bytes.size)
    return s!"code {ranges}; equal {old == new}" :: pages
  match test with
  | .ok result => result.forM IO.println
  | .error e => throw (IO.userError e)
