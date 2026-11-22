import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet CLI StoredNeeded
def main (args : List String) : IO UInt32 := do
  let [file,dest] := args | return 2
  let b ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let some s ← IO.ofExcept (pathNameSource b) | return 3
  let a := "x".toUTF8
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let goals := (roles.map fun role => appendPathComponent ((ShrinkPath.occurrences role.strings Prod.fst Prod.snd).1.join.getD {}) a).toArray
  let p ← IO.ofExcept (prepare b s 29)
  let some first := p.sites[0]? | return 4
  IO.println s!"roles={roles.length} sites={p.sites.size} paired={roles.zip p.sites.toList |>.all (fun (r,site) => r.pool == site.pool.bytes)}"
  IO.println s!"field={first.field.pos},old={first.old},new={repr (PathIndex.choose p.sites a first goals)}"
  let ret := stored b s 29 a (goals:=goals)
  match ret with
  | .error why => IO.println s!"stored refuses {why}"
  | .ok out =>
    IO.FS.writeBinFile dest out
    let some t ← IO.ofExcept (pathNameSource out) | return 5
    let old ← IO.ofExcept (initialObjectsAt b s)
    let new ← IO.ofExcept (initialObjectsAt out t)
    let actual := mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some (appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) a))]) s.meaning
    IO.println s!"objects={old==new},names={normalize t.meaning == actual},wire={(validateBytes out).isOk},reloc={(retainRuntimeRelocations b out).isOk}"
    let fa : FlagArgs := {values := [("--output",.inl dest),("--add-rpath",.inr a)],files:=#[file]}
    let requested := appendPathComponent ((← IO.ofExcept (Run.dynStrings e .runpath)).getLast?.getD {}) a
    IO.println s!"preflight={repr ((pathOrNeededBytes fa {} b out).map (fun pair => pair.1==out))}"
    IO.println s!"ready={repr ((storedRoleAppend fa {} b e s a requested).map (fun next => next==out))}"
  return 0
