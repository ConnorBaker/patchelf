import ObjectAcquisition
import FileResult
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded
def examine (src : ByteArray) (i : Nat) : Except String (List String) := do
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)]}
  let e := (← (parse src).mapError parseErrorMessage).elf
  let some (.perRole s _ _) := addPathRequest? a src e | throw "other request"
  let some site := namedAppendIndex? e s.view.format | throw "no named path"
  let p ← prepare src s 29 (keepInPlace:=true)
  let p := {p with sites := p.sites.push site}
  let ws := PathIndex.words p.format (p.sites.toList.map (·,i)) ++ p.fixed
  let out := emit src ws
  let some t ← pathNameSource out | throw "no target"
  let old ← initialObjectsAt src s
  let fresh ← initialObjectsAt out t
  let resources := match NonemptyObjects.fromOriginal src ws s with
    | .ok _ => "ok" | .error why => why
  let roles := s.worlds.flatMap (·.2)
  let vs := s.view.sections.any (·.kind == 0x6ffffffe)
  let linked ← pathObjects src s
  return [s!"{i} object={resources} bytes-equal={old == fresh} linked={repr (linked.map (fun x => (x.file,x.memory)))}",
    s!"uses={(roles.map (fun r => r.uses.size)).eraseDups} sectionsHaveVerNeed={vs} rolesHaveVerNeed={roles.any (fun r => r.rows.any (·.1==0x6ffffffe))}"]
def main (fs : List String) : IO Unit := do
  for f in fs do
    let src ← IO.FS.readBinFile f
    IO.println ((System.FilePath.mk f).fileName.getD f)
    for i in [42,100] do IO.println (examine src i)
