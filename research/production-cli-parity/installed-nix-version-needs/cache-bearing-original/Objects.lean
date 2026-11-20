import Patchelf.CLI.Flags
open Patchelf.Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  let [original, dst] := args | throw (IO.userError "expected source and published file")
  let src ← IO.FS.readBinFile original
  let out ← IO.FS.readBinFile dst
  let a ← IO.ofExcept (initialObjects src)
  let b ← IO.ofExcept (initialObjects out)
  let result := retainObjectValues src out a b
  let indexed := a.1.zip b.1 |>.foldl (init := 0) fun n (old,new) => n+(if old.1 != new.1 then 1 else 0)
  IO.println s!"linked={a.1.length},{b.1.length} unequalTableOrdinals={indexed} rawMeaningsEqual={a==b} publicObjectCheck={repr result} worldCount={a.2.length}"
