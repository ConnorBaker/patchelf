import Editor.SearchPath
open Editor.SearchPath
namespace Old
def shrinkDirs [Monad m] (probe : ByteArray → m Bool) (dirs : List ByteArray)
    (needed prefixes : List ByteArray) (trace : Option (ByteArray → m Unit) := none) : m ByteArray := do
  let mut pending := needed
  let mut result := #[]
  let unrestricted := prefixes.isEmpty
  for dir in dirs do
    let relative := (unrestricted || !dir.isEmpty) && dir[0]? != some 47
    if !relative then
      unless prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p) do
        if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH because of non-allowed prefix".toUTF8)
        continue
      let base := dir.push 47
      let rest ← pending.filterM fun name => return !(← probe (base ++ name))
      if rest.length == pending.length then
        if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH".toUTF8)
        continue
      pending := rest
    result := result.push dir
  if !unrestricted then return result.foldl append ByteArray.empty
  if result.size == 1 && result[0]! == ByteArray.empty then return ":".toUTF8
  return (result.toList.intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty

end Old
def hoisted [Monad m] (probe : ByteArray → m Bool) (prefixes : List ByteArray)
    (trace : Option (ByteArray → m Unit)) (s : Selection) (dir : ByteArray) : m Selection := do
  if (prefixes.isEmpty || !dir.isEmpty) && dir[0]? != some 47 then return (s.1,s.2.push dir)
  unless prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p) do
    if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH because of non-allowed prefix".toUTF8)
    return s
  let base := dir.push 47
  let rest ← s.1.filterM fun name => return !(← probe (base ++ name))
  if rest.length == s.1.length then
    if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH".toUTF8)
    return s
  return (rest,s.2.push dir)


def hoistedShrink [Monad m] (probe : ByteArray → m Bool) (dirs ns : List ByteArray) : m ByteArray := do
  let (_,ds) ← dirs.foldlM (hoisted probe [] none) (ns,#[])
  return render ds

@[noinline] def probe (reads : IO.Ref Nat) (name : ByteArray) : IO Bool := do
  reads.modify (· + name.size)
  return name[0]? == some 0

def main (args : List String) : IO Unit := do
  let [method,n,k,loops] := args | throw <| IO.userError "method width names loops"
  let n := n.toNat!; let k := k.toNat!; let loops := loops.toNat!
  let dir := ByteArray.mk (Array.replicate n 47)
  let names := (List.range k).map fun i => s!"libslot{i}.so".toUTF8
  let reads ← IO.mkRef 0
  let tic ← IO.monoNanosNow
  for _ in [:loops] do
    let out ← match method with
      | "selected" => Old.shrinkDirs (probe reads) [dir] names []
      | "visit" => Editor.SearchPath.shrinkDirs (probe reads) [dir] names []
      | "hoisted" => hoistedShrink (probe reads) [dir] names
      | _ => throw <| IO.userError method
    unless out.isEmpty do throw <| IO.userError "wrong result"
  let t ← IO.monoNanosNow
  let expected := names.foldl (fun sum lib => sum+n+1+lib.size) 0
  unless (←reads.get) == expected*loops do throw <| IO.userError "wrong observations"
  IO.println (t-tic)
