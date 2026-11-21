import Single
open Patchelf Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "ordered equal-shadow source")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  let out ← IO.ofExcept (Single.moveRawPool src s "$ORIGIN/../lib".toUTF8 true)
  let (old,ow) ← IO.ofExcept (initialObjects src)
  let (new,nw) ← IO.ofExcept (initialObjects out)
  IO.println s!"linked equal {old == new}"
  for ((pg,ors),(_,nrs)) in ow.zip nw do
    for ((o,n),k) in (ors.zip nrs).zipIdx do
      for (name,l,r) in [("declared",o.1,n.1),("runtime",o.2,n.2)] do
        for ((x,y),rank) in (l.zip r).zipIdx do
          if x != y then
            let (tab,sym,f,sz,bytes) := x
            let (tab',sym',f',sz',bytes') := y
            let offs := do let a ← bytes; let b ← bytes'; return (List.range (min a.size b.size)).filter fun i => a[i]? != b[i]?
            IO.println s!"{pg}/{k} {name} #{rank} {tab}:{sym}->{tab'}:{sym'} fileEqual={f==f'} memSize={sz}->{sz'} changed={offs.map (·.take 5)}"
