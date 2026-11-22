import FirstOffer
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded
def examine (src : ByteArray) := do
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)]}
  let e := (← (parse src).mapError parseErrorMessage).elf
  let some (.perRole s arg named) := addPathRequest? a src e | throw "other request"
  let some site := namedAppendIndex? e s.view.format | throw "no named path"
  let p ← prepare src s 29 (keepInPlace:=true)
  let p := {p with sites := p.sites.push site}
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let goal := fun (r : PathNameRole) => appendPathComponent
    ((ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.getD {}) arg
  let goals := (roles.map goal).toArray.push named
  let q ← StoredReadIndex.priorFromOriginal src arg p goals
  return q.words.head?.map (fun (word : Span × ByteArray) => (word.1.pos,StoredNeeded.index p.format word.2))
def main (files : List String) : IO Unit := do
  for f in files do
    let src ← IO.FS.readBinFile f
    IO.println (examine src)
