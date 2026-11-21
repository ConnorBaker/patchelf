import SourceImports
import CoordinateFrame
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
open VersionSupport Patchelf.Research.Soname
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private def qualify (src : ByteArray) (ws : Words) (s t : PathNameSource) : Except String Unit := do
  let ⟨fmt⟩ ← demand (t.view.format.wide=s.view.format.wide ∧ t.view.format.msb=s.view.format.msb) "format"
  let cell ← licensedCell src ws
  for (w,u) in s.worlds.zip t.worlds do
    for (r,v) in w.2.zip u.2 do
      let ⟨names⟩ ← demand (v.symbols=r.symbols) "names"
      let ⟨h⟩ ← OrderedImports.cellsAt src ws s t r {v with rows:=r.rows} names cell
      let ⟨sel⟩ ← allFacts (P:=fun k : Nat => (roots v).filter (·.1 == k)=(roots r).filter (·.1 == k))
        (fun _ => demand _ "selection") [6,0x6ffffff0]
      let ⟨ndef⟩ ← demand (defRoots v=#[]) "local version definition"
      have keep := SelectedCoordinates.agree h (by cases i : t.view.format; cases j : s.view.format; simp_all)
        (by intro k hk; unfold SelectedCoordinates.address dynamicValue; rw [sel k hk]) ndef
      let _ := keep
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "original ELF")
  let src ← IO.FS.readBinFile path
  let ws := [(⟨0xfd00,16⟩,src.extract 0xfdf0 0xfe00),(⟨0xfdf0,16⟩,src.extract 0xfd00 0xfd10)]
  let out := emit src ws
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original")
  let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing candidate")
  let before ← IO.ofExcept (atSource src s)
  let after ← IO.ofExcept (atSource out t)
  let old ← IO.ofExcept (importsAt src s before)
  let new ← IO.ofExcept (importsAt out t after)
  let count := old.foldl (fun a w => a+(w.2.map Array.size).sum) 0
  let projected := (s.worlds.zip t.worlds).all fun (w,u) => (w.2.zip u.2).all fun (r,v) =>
    roots r != roots v && [6,0x6ffffff0].all fun tag => (roots r).filter (·.1 == tag) == (roots v).filter (·.1 == tag)
  let admitted := if keys : OrderedImports.symbolWorlds s=OrderedImports.symbolWorlds t then (OrderedImports.source src ws s t keys).isOk else false
  let () ← IO.ofExcept (qualify src ws s t)
  unless src != out && projected && before==after && old==new && count==470 && (check src s out t).isOk && !admitted do
    throw (IO.userError "unexpected coordinate-order result")
  IO.println s!"same selected addresses, changed tag order: {count} equal ordered bindings, guard and two-selector frame pass, tag-order rights refuse"
