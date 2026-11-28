import ElfTheory.FirstPath
open Editor Editor.Header ElfTheory
private abbrev apart (ws : Writes) := ws.Pairwise (fun (p,x) (q,y) => (Area.mk p x.size).overlaps ⟨q,y.size⟩ = false)

private def overlapCheck (b : ByteArray) := do
  let f := format b
  let rep := VersionEdit.change fun x => if x == "libold.so".toUTF8 then "box".toUTF8 else x
  let inp ← TableReplacement.acquire? b rep
  let p ← inp.prepare? false
  let ((_,_),(_,ss)) ← (directory b).toOption
  let [dyn] := ss.toList.filter (fun (s : Entry) => s.kind == 6) | none
  let pool ← ss[dyn.info]?
  let addr := pool.base+f.rowOffset false
  let echo := f.putWord addr 0 pool.file.pos
  let different := f.putWord addr 0 (pool.file.pos+1)
  let ws := p.fields.writes
  let v := VersionOwners.Runtime.route (emit b ws)
  let same := VersionOwners.Runtime.route (emit b (ws++[echo]))
  let other := VersionOwners.Runtime.route (emit b (ws++[different]))
  let answer := fun (r : Option NeededRead.Layout) => r.map (fun (l : NeededRead.Layout) => l.pool.pos)
  return (addr,pool.file.pos,p.fields.target.pos,decide (apart (ws++[echo])),
    decide (apart (ws++[echo,echo])),answer v,answer same,answer other)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected selected SET output")
  let b ← IO.FS.readBinFile file
  let some (word,old,target,sparse,eager,bound,same,other) := overlapCheck b | throw (IO.userError "no fixed extension")
  unless old == target && target == 932 && sparse && !eager && bound == some target && same == bound && other.isNone do
    throw (IO.userError s!"unexpected {word} {old} {target} {sparse} {eager} {bound} {same} {other}")
  IO.println s!"word {word}, pool {target}; sparse/eager disjoint {sparse}/{eager}; actual roots {bound}/{same}/{other}"
