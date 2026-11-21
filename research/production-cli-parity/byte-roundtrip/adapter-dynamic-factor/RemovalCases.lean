import Patchelf.Elf.OpToElfFactor
open Patchelf.Elf Patchelf.Elf.Adapter

def main (args : List String) : IO Unit := do
  let [path, lib, output] := args | throw (IO.userError "expected input, required library, output prefix")
  let original ← IO.ofExcept ((parse (← IO.FS.readBinFile path)).mapError reprStr)
  let e := original.elf
  let typed ← IO.ofExcept ((ofElfFile e).mapError reprStr)
  let some rows := e.dynamic | throw (IO.userError "missing DYNAMIC")
  if h : typed.dynamic.isSome then
    for (op, next) in [("rpath", removeRpath typed h), ("needed", removeNeeded typed lib h)] do
      let model := toElfFile e next
      let bytes := encode model
      let reopened ← IO.ofExcept ((parse bytes).mapError reprStr)
      let some result := reopened.elf.dynamic | throw (IO.userError "lost DYNAMIC")
      let pathRows := fun (ds : Array DynEntry) => (ds.filter DynEntry.isRpathish).size
      let neededRows := fun (ds : Array DynEntry) => (ds.filter fun r => decide (r.tag = .needed)).size
      let (was, now) := if op == "rpath" then (pathRows rows, pathRows result) else (neededRows rows, neededRows result)
      if (op == "needed" && was != 1) || now != 0 then throw (IO.userError s!"unexpected row count {was} to {now}")
      if op == "rpath" && neededRows result != neededRows rows then throw (IO.userError "lost NEEDED")
      if op == "needed" && pathRows result != pathRows rows then throw (IO.userError "lost path")
      IO.FS.writeBinFile (output ++ "." ++ op) bytes
      IO.println s!"{op} selected {was} to {now}, path={pathRows result}, needed={neededRows result}, output={bytes.size}"
  else throw (IO.userError "missing typed DYNAMIC")
