import RootSuffix

open Editor Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [file, skip, full, later] := args | throw (IO.userError "expected file, skipped rows and two spellings")
  let some k := skip.toNat? | throw (IO.userError "invalid row count")
  let bytes ← IO.FS.readBinFile file
  let .ok (f,table,pool) := neededInput bytes | throw (IO.userError "failed named input")
  let suffix := table.extract (k*(2*f.width)) table.size
  unless (RootSuffix.atRoot f table pool).toOption == some full.toUTF8 &&
         (RootSuffix.atRoot f suffix pool).toOption == some later.toUTF8 &&
         (printPath? bytes).toOption == some (some full.toUTF8) do
    throw (IO.userError "named path projections differ")
