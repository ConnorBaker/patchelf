import JoinedObjects
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource I386Image
def main (args : List String) : IO Unit := do
  let [f] := args | throw (IO.userError "file")
  let src ← IO.FS.readBinFile f
  let q ← IO.ofExcept (acquire src "$ORIGIN/../lib".toUTF8 true)
  let dec ← IO.ofExcept (pathObjects src q.s)
  let some o := dec.find? (fun o => o.table == 25 && o.symbol == 114) | throw (IO.userError "object absent")
  let m := q.p.model src q.s.view.format
  let projected ← IO.ofExcept (phtWorlds m.v m.ph .both)
  let some (_,old::_) := q.s.worlds.head? | throw (IO.userError "no original role")
  let fresh := projected[0]!.2.1
  let a := o.memory.pos
  let n := o.memory.len
  let left ← IO.ofExcept (initialOffset old.layers src.size a)
  let right ← IO.ofExcept (initialOffset fresh src.size a)
  let before ← IO.ofExcept (objectPayload q.s.view src old.layers o.memory)
  let after ← IO.ofExcept (objectPayload m.v (image q.p src) fresh o.memory)
  let status := fun (x : Except String (PLift (objectPayload m.v (image q.p src) fresh o.memory=objectPayload m.v src fresh o.memory))) =>
    match x with | .ok _ => "held" | .error e => e
  IO.println s!"{f}: table25 symbol114 VA {a}, length {n}, first physical origin {left}/{right}, payload equal {before==after}, {status (q.memory m.v fresh o.memory)}"
  if f == "nonzero" then
    unless left == some 0x1fbb8 && right == some 0x1cbb8 && before == (4,some ⟨#[1,0,0,0]⟩) && before == after do throw (IO.userError "incorrect nonzero outcome")
  else
    unless n==1152 && before != after && (q.memory m.v fresh o.memory).isOk==false do throw (IO.userError "incorrect sorted shadow outcome")
