import ElfTheory.TableReplacement

open ElfTheory Editor.Header

private def acquisitions (src : ByteArray) := do
  let op := VersionEdit.change fun s => if s == "libold.so".toUTF8 then "box".toUTF8 else s
  let i ← TableReplacement.acquire? src op
  let b ← TableExtent.acquire? src i.original i.length true
  let sites := TableExtent.original i.original :: i.original.refs.map NeededRead.Ref.word ++ b.sites
  let view := b.view src i.length
  let rebound ← VersionOwners.Runtime.routeView view
  let read (v : View) (l : NeededRead.Layout) (extra : List Area) :=
    ((PoolUses.queryWith extra v.size l).run v).toOption
  let pair v l := (read v l [], read v l sites)
  return (pair src i.original, pair view rebound, (i.prepare? true).isSome)

def main (files : List String) : IO UInt32 := do
  let mut found := #[]
  for file in files do
    let some (before, after, allowed) := acquisitions (← IO.FS.readBinFile file) | return 1
    let objects (r : Option PoolUses.Observation) := r.map fun (x : PoolUses.Observation) =>
      x.2.map fun (y : PoolUses.Object) => (y.1.pos, y.1.len)
    IO.println s!"{file}: {objects before.1} → {objects after.1}, expanded {objects before.2} → {objects after.2}, prepare {allowed}"
    found := found.push (before,after,allowed)
  let [(p,q,pool),(n,m,neighbor),(a,_,left),(b,_,right),(c,_,badLeft),(d,_,badRight)] :=
    found.toList | return 2
  unless p.1.isSome && q.1.isSome && p.1 != q.1 && p.2.isSome && p.2 == q.2 && !pool &&
      n.1.isSome && n == m && neighbor do return 3
  unless left && right && a.1 != b.1 && a.2 == b.2 do return 4
  unless !badLeft && !badRight && c.1.isNone && d.1.isSome && c.2.isNone && d.2.isNone do return 5
  return 0
