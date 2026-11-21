import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "input output")
  let src ← IO.FS.readBinFile a
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let tab : StringTable := ⟨pool.file.bytes src⟩
  let some foo := tab.findOffsetOf "libfoo.so".toUTF8 | throw (IO.userError "foo")
  let some bar := tab.findOffsetOf "libbar.so".toUTF8 | throw (IO.userError "bar")
  let some dup := tab.findOffsetOf "__gmon_start__".toUTF8 | throw (IO.userError "weak spelling")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let some first := rows.toList.findIdx? (fun r => r.1==1 && r.2==bar) | throw (IO.userError "first")
  let some later := rows.toList.findIdx? (fun r => r.1==1 && r.2==foo) | throw (IO.userError "later")
  let some debug := rows.toList.findIdx? (fun r => r.1==21) | throw (IO.userError "debug")
  let mut out := emit src [(⟨pool.file.pos+dup,10⟩,"libfoo.so".toUTF8.push 0)]
  out ← IO.ofExcept (v.format.put out v.format.dynamic (dyn.file.pos+first*v.format.dynamic.size) .value dup)
  out ← IO.ofExcept (v.format.put out v.format.dynamic (dyn.file.pos+debug*v.format.dynamic.size) .tag 1)
  out ← IO.ofExcept (v.format.put out v.format.dynamic (dyn.file.pos+debug*v.format.dynamic.size) .value bar)
  IO.FS.writeBinFile (b++"-plain") out
  let some index := v.sections.toList.findIdx? (· == dyn) | throw (IO.userError "dynamic section index")
  let sym ← IO.ofExcept (v.section src ".symtab")
  let cell := v.format.dynamic.locate .value (dyn.file.pos+later*v.format.dynamic.size)
  out ← IO.ofExcept (v.format.put out v.format.symbol (sym.file.pos+v.format.symbol.size) .info 1)
  out ← IO.ofExcept (v.format.put out v.format.symbol (sym.file.pos+v.format.symbol.size) .link index)
  out ← IO.ofExcept (v.format.put out v.format.symbol (sym.file.pos+v.format.symbol.size) .fileSize cell.len)
  out ← IO.ofExcept (v.format.put out v.format.symbol (sym.file.pos+v.format.symbol.size) .value (dyn.addr+cell.pos-dyn.file.pos))
  IO.FS.writeBinFile b out
  IO.println s!"indices first={dup} later={foo}; retained-cell={cell.pos},{cell.len}; cursor={(dependencyCursor out).isSome} objects={(i386PathObjects out).isOk}"
