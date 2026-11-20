import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "input")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let r ← IO.ofExcept (v.directStringRole src "runtime DYNAMIC origin" "ambiguous tag" "missing tag")
  let i ← IO.ofExcept (uniqueIndex v.sections (·.kind == 6) "SHT_DYNAMIC")
  let some sec := v.sections[i]? | throw (IO.userError "section missing")
  let some pool := v.sections[sec.link]? | throw (IO.userError "linked pool missing")
  let rows ← IO.ofExcept (v.format.rows src sec.file)
  let linked ← IO.ofExcept (refStrings (pool.file.bytes src) rows)
  let runtime ← IO.ofExcept (refStrings (r.pool.bytes src) r.rows)
  let gate := match StoredRunpath.observe src with | .error e => e | .ok _ => "admitted"
  IO.println s!"physical={sec.file.pos},{r.table.pos} rowsEqual={rows == r.rows} refsEqual={linked == runtime} counts={linked.size},{runtime.size} gate={gate}"
