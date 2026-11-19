import ReferencePath
open ElfDenotation Growth LocalRoles SelectedHash GNURoleQuery

def main (args : List String) : IO Unit := do
  let [left,right] := args | throw (IO.userError "LEFT RIGHT")
  let a ← IO.ofExcept (DirectBoundary.readBoundary (Buffer.ofByteArray (← IO.FS.readBinFile left)))
  let b ← IO.ofExcept (DirectBoundary.readBoundary (Buffer.ofByteArray (← IO.FS.readBinFile right)))
  let queries := [[],[47,108,105,98]] ++ (List.range a.hash.symbols.length).map (names a.hash.symbols) ++
    (List.range b.hash.symbols.length).map (names b.hash.symbols)
  let check (allow : Bool) := queries.all fun query =>
    let x := gnuQuery a.hash (context (roles a.image) (fun _ _ => allow)) query
    let y := gnuQuery b.hash (context (roles b.image) (fun _ _ => allow)) query
    x == y && x == some (.ok [])
  if check true && check false then IO.println s!"queries={queries.length};contexts=2;equal=true;all-empty=true"
  else throw (IO.userError "lookup differs or has a nonempty answer")
