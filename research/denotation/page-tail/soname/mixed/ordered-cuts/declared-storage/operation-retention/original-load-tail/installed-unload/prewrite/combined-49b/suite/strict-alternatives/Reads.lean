import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def summary (src out : ByteArray) : Except String (List String) := do
  let d ← InitialLoadTail.fromImage src
  let v ← view out
  let mut ans := [s!"retain={repr (InitialLoadTail.retain d v out)}; place={repr ((InitialLoadTail.place d out).map (· == out))}"]
  for (mode,reads) in d do
    let (ls,_) ← InitialLoadTail.activation v out mode
    for (s,want) in reads do
      let mut ds := #[]
      let got ← objectPayload v out ls s
      for j in [:s.len] do
        let byte := fun (o : ObjectPayload) => ((o.2.get? (j/4096)).bind (·[j%4096]?)).getD 0
        if byte want != byte got then
          let i ← initialOffset ls out.size (s.pos+j)
          ds := ds.push (j,i,byte want,byte got)
      let active := match mode with | .linuxMain => "main" | .glibcOpened => "opened" | .both => "both"
      ans := ans ++ [s!"{active} {s.pos}+{s.len} changed {ds.size}: {repr (ds.extract 0 6)}"]
  return ans
def main (args : List String) : IO Unit := do
  for dir in args do
    let x ← IO.FS.readBinFile (dir++"/source")
    let y ← IO.FS.readBinFile (dir++"/output")
    IO.println s!"{dir}: {repr (summary x y)}"
