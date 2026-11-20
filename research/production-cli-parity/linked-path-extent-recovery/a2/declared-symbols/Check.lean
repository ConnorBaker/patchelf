import Patchelf.Elf.RuntimePathStop
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

def compareRoles (v : View) (bs : ByteArray) (useRuntime : Bool) := do
  let role ← v.directStringRole bs "runtime origin" "runtime coordinate" "missing tag"
  let symAddr ← StoredRunpath.uniqueValue role.rows.toList 6
  let i ← uniqueIndex v.sections (fun s => s.kind == 11 && s.addr == symAddr) "DYNSYM"
  let some sym := v.sections[i]? | throw "missing symbol section"
  let targets ← v.backing bs symAddr sym.file.len
  let some linked := v.sections[sym.link]? | throw "missing symbol-linked pool"
  let pool := if useRuntime then role.pool else linked.file
  StoredRunpath.names v.format ((if useRuntime then targets else sym.file).bytes bs) (pool.bytes bs)

def main (args : List String) : IO Unit := do
  let input :: output :: rest := args | return
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  let orig ← IO.ofExcept (view src)
  let dest ← IO.ofExcept (view out)
  let showNames := fun (ns : Array (Option ByteArray)) => reprStr (ns.map (Option.map (·.data)))
  for useRuntime in [false,true] do
    let a ← IO.ofExcept (compareRoles orig src useRuntime)
    let b ← IO.ofExcept (compareRoles dest out useRuntime)
    IO.println s!"{input} runtime={useRuntime} {showNames a} -> {showNames b}"
  IO.println s!"pureMatches={((← IO.ofExcept (RuntimePathStop.remove src)) == out)}"
  main rest
