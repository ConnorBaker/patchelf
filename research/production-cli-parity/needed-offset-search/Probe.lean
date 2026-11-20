import Patchelf.Elf.StoredNeeded

open Patchelf.Elf.StoredNeeded

def main (args : List String) : IO Unit := do
  let [path, query] := args | throw <| IO.userError "expected file and query"
  let file ← IO.FS.readBinFile path
  let t ← IO.monoNanosNow
  let .ok (((_,s::_),_),_) := (select file.size).run file | throw <| IO.userError "no site"
  let start ← IO.monoNanosNow
  let q := query.toUTF8
  let result := s.choose (q,q)
  IO.println (repr result)
  let finish ← IO.monoNanosNow
  IO.println s!"{file.size} {s.runtime.bytes.size} {s.linked.bytes.size} {start-t} {finish-start}"
