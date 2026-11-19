import PathOrderProjection
open ElfDenotation Growth LocalRoles DirectBoundary SelectedHash GNURoleQuery

def main (args : List String) : IO Unit := do
  let sought :: targets := args | throw (IO.userError "SYMBOL FILE...")
  for file in targets do
    let bytes := Buffer.ofByteArray (← IO.FS.readBinFile file)
    IO.println ("file\t" ++ file)
    match readBoundary bytes with
    | .error err => IO.println ("Boundary.error\t" ++ err)
    | .ok b =>
      let text := sought.toUTF8.data.toList
      let ctx : Context := fun _ _ _ => true
      match gnuQuery b.hash ctx text with
      | some (.ok [idx]) =>
        let some sym := b.hash.symbols[idx]? | throw (IO.userError "missing symbol")
        let (name,other,owner) := meaning (roles b.image) b.hash.order sym
        let .named resolved := name | throw (IO.userError "unnamed symbol")
        IO.println s!"row\t{idx}\t{resolved.val}\t{other}\t{owner}"
      | _ => IO.println "no unique GNU candidate"
      match checkedGNU b.hash ctx text with
      | .ok (some [idx]) => IO.println s!"checked.index\t{idx}"
      | .error err => IO.println ("checked.error\t" ++ err)
      | _ => IO.println "no unique checked candidate"
