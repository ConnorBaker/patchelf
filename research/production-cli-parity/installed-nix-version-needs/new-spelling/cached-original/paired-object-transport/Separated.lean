import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def observe (src : ByteArray) : Except String (ByteArray × List (List ByteArray)) := do
  let some roles ← pathNameSource src | throw "missing roles"
  let v := roles.view
  let some symtab := v.sections[36]? | throw "no static symbol table"
  let word := v.format.field src v.format.symbol (symtab.file.pos+4*v.format.symbol.size)
  let [_obj] ← objectRowsAt true v src (256^v.format.word) false 36 1 (fun _ => word) | throw "missing symbol"
  let some span := _obj.file | throw "missing file span"
  return (span.bytes src,← roles.worlds.mapM fun (_,rs) => rs.mapM fun r =>
    v.runtimeBytes (some r.layers) src _obj.memory.pos _obj.memory.len)
def main (args : List String) : IO Unit := do
  let [name] := args | return
  let src ← IO.FS.readBinFile name
  let a ← IO.ofExcept (observe src)
  for off in [0x334, 0x800b18+20] do
    let out := src.set! off (src[off]! ^^^ 1)
    let b ← IO.ofExcept (observe out)
    IO.println s!"offset={off} section equal={a.1==b.1} mapped equality per role={List.zipWith (fun x y => List.zipWith (·==·) x y) a.2 b.2}"
