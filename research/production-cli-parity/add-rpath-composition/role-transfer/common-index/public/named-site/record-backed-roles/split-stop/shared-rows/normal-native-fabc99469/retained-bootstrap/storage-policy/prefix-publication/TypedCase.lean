import TypedFile
open Patchelf Elf CLI ClassView EarlierRoot PrefixAdd
def main (opts : List String) : IO Unit := do
  let [i,arg] := opts | throw (IO.userError "source component")
  let src ← IO.FS.readBinFile i
  let o ← IO.ofExcept (PrefixAdd.original src arg.toUTF8 "dest" "source")
  let m ← IO.ofExcept (typed o.q)
  let _ ← IO.ofExcept (namedFile o m)
  let old ← IO.ofExcept (runtimeRelocations src)
  IO.println (m.ph.size,m.sh.size,m.elf.dynamic.map Array.size,m.elf.dynstr.map (·.bytes.size),old.2.size)
