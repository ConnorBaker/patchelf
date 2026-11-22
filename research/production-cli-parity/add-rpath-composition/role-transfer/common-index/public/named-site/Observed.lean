import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet

def reading (src : ByteArray) : Except String (List String) := do
  let e := (← (parse src).mapError parseErrorMessage).elf
  let some s ← pathNameSource src | throw "no roles"
  let some named := namedAppendIndex? e s.view.format | throw "no named path"
  let text := fun raw => (raw.bind String.fromUTF8?).getD "unreadable"
  let role := fun (linked : Bool) (r : PathNameRole) => do
    let some j := r.rows.findIdx? (fun row => pathTag row.1) | throw "missing path"
    let start := r.extent.pos+j*s.view.format.dynamic.size
    let span ← if linked then pure (Span.mk start s.view.format.dynamic.size)
      else s.view.runtimeOrigin (some r.layers) src start s.view.format.dynamic.size
    let n := (s.view.format.dynamic.locate .value span.pos).pos
    let i := r.rows[j]!.2
    return s!"{j} {n} {i} {text (StringTable.lookup ⟨r.pool⟩ i)}"
  let linked ← s.linked.toList.mapM fun r => do return "linked " ++ (← role true r)
  let mapped ← s.worlds.mapM fun (page,rs) => rs.mapM fun r => do return s!"{page} " ++ (← role false r)
  return [s!"named {named.field.pos} {named.old} {text (named.pool.lookup named.old)}"] ++ linked ++ mapped.flatten

def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  for row in ← IO.ofExcept (reading (← IO.FS.readBinFile file)) do IO.println row
  return 0
