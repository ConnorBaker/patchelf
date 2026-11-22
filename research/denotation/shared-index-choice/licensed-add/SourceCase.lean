import Acquire
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded
def examine (src : ByteArray) (i : Nat) := do
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)]}
  let e := (← (parse src).mapError parseErrorMessage).elf
  let some (.perRole s arg named) := addPathRequest? a src e | throw "other request"
  let some site := namedAppendIndex? e s.view.format | throw "no named path"
  let p ← prepare src s 29 (keepInPlace:=true)
  let p := {p with sites := p.sites.push site}
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let goal := fun (r : PathNameRole) => appendPathComponent
    ((ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.getD {}) arg
  let q ← StoredReadIndex.certificate src arg p s ((roles.map goal).toArray.push named) i
  return (p.sites.size,q.objects.length,(q.reads.map (fun (r : Span) => (r.pos,r.len))).eraseDups,
    ((q.words.map (fun (w : Span × ByteArray) => (w.1.pos,w.1.len))).eraseDups))
def main (inputs : List String) : IO Unit := do
  for f in inputs do
    let src ← IO.FS.readBinFile f
    for i in [42,100,356] do IO.println (i,examine src i)
