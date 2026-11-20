import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView

def rows (s : PathNameSource) (keep : Nat → Bool) :=
  let proj := fun (r : PathNameRole) => r.rows.filter fun kv => keep kv.1
  (s.linked.map proj,s.worlds.map fun (pg,rs) => (pg,rs.map proj))

def compare (src out : ByteArray) (forced : Bool) : Except String String := do
  let some a ← pathNameSource src | throw "missing original"
  let some b ← pathNameSource out | throw "missing result"
  let av ← PathVersionNeeds.atSource src a
  let bv ← PathVersionNeeds.atSource out b
  let ai ← PathVersionNeeds.importsAt src a av
  let bi ← PathVersionNeeds.importsAt out b bv
  let raw := rows a (fun _ => true) == rows b (fun _ => true)
  let non := rows a (fun t => t != 15 && t != 29) == rows b (fun t => t != 15 && t != 29)
  let sel := fun n => [6,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains n
  let useRows := a.worlds.map fun (pg,rs) => (pg,rs.map PathNameRole.uses)
  let chk := (MappedPathSet.checkElected src a b "$ORIGIN/providers".toUTF8 forced out).map (fun _ => ())
  return s!"{(raw,non,rows a sel == rows b sel,MappedPathSet.policies a == MappedPathSet.policies b,av == bv,ai == bi)} {repr chk} {repr useRows}"

def main (args : List String) : IO Unit := do
  let src :: rest := args | throw (IO.userError "expected original and targets")
  let before ← IO.FS.readBinFile src
  for name in rest do
    IO.println s!"{name} {repr (compare before (← IO.FS.readBinFile name) (!name.contains "runpath"))}"
