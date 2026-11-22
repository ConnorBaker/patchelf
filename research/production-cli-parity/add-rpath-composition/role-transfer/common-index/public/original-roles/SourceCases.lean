import Source
open Patchelf Elf ClassView MappedPathSet StoredNeeded CLI RoleAppend
def main (args : List String) : IO UInt32 := do
  let [file,dest] := args | return 2
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | return 3
  let p ← IO.ofExcept (prepare src s 29)
  let arg := "x".toUTF8
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let goals := (roles.map (request arg)).toArray
  let checked := do
    let result ← qualify src arg p goals s
    let q := result.2
    let mut origins := #[]
    for (r,k) in roles.zipIdx do
      let area ← atRole q k r
      origins := origins.push (area.val.pos,String.fromUTF8! (request arg r))
    return (emit src q.words,q.code,origins)
  match checked with
  | .error msg => IO.println ("refused: " ++ msg)
  | .ok (out,i,origins) => IO.FS.writeBinFile dest out; IO.println s!"code={i} role-origins={repr origins}"
  return (0 : UInt32)
