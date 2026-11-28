import ElfTheory.PoolUses

open ElfTheory Editor Header

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "two files")
  let src ← IO.FS.readBinFile a
  let other ← IO.FS.readBinFile b
  let different := (List.range src.size).filter (fun i => src[i]? != other[i]?)
  IO.println s!"different {different}"
  let some l := VersionOwners.Runtime.route src | throw (IO.userError "original route failed")
  let some ll := VersionOwners.Runtime.route other | throw (IO.userError "edited route failed")
  let q := PoolUses.query src.size l
  let r := q.run src
  let ss := q.spans src
  let tt := (PoolUses.query other.size ll).spans other
  let (names,obs) ← IO.ofExcept r
  let (n,holds) := (names.length,obs.length)
  IO.println s!"pool names={n}, objects={holds}, value equal={((PoolUses.query other.size ll).run other).toOption == r.toOption}, traces {ss.length} / {tt.length}; trace equal {ss == tt}, every original read unchanged {ss.all (fun a => a.bytes src == a.bytes other)}"
  IO.println s!"changed site occurs in source trace {different.any (fun i => ss.any (fun a => a.pos ≤ i && i < a.stop))}"
