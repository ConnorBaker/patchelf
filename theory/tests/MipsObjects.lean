import ElfTheory.DynamicRows
import ElfTheory.PoolUses
open ElfTheory Editor.Header

/-! From theory, run lake env lean --run tests/MipsObjects.lean. Both inputs ship with upstream. -/

private def readObjects (b : ByteArray) (target : Area) : Except String (List PoolUses.Object) := do
  let ((_,ps),(_,ss)) ← readDirectory b
  let some dyn := ps.find? (fun (p : Entry) => p.kind == 2) | throw "missing PT_DYNAMIC"
  let f := format b
  let rows ← DynamicRows.scan f (dyn.file.bytes b)
  (PoolUses.objectsFor [target] b.size ps ss f rows).run.run b

private def checkFile (b : ByteArray) : Except String Unit := do
  let f := format b
  let object : Area := ⟨0x7e8,4⟩
  let containsObject := fun (objects : List PoolUses.Object) => objects.countP fun (memory,spans) =>
    memory == ⟨0x4007e8,4⟩ && spans == [(object,object.bytes b)]
  let count := containsObject (← readObjects b ⟨0x7eb,1⟩)
  unless count == 2 do throw s!"expected two object declarations, got {count}"
  unless containsObject (← readObjects b ⟨0x7ec,1⟩) == 0 do throw "object subscribed to its neighbor"
  let relInfo := fun (index : Nat) => emit b [(0x468, f.encode (index*256+127) 4)]
  unless containsObject (← readObjects (relInfo 10) object) == 2 do throw "last symbol ordinal refused"
  match readObjects (relInfo 11) object with
  | .error "relocation escapes symbol roster" => pure ()
  | _ => throw "accepted a relocation outside the symbol roster"
  match readObjects (emit b [(0x2bc, f.encode 10 4)]) object with
  | .error "invalid SysV hash dimensions" => pure ()
  | _ => throw "accepted a dynamic hash with a different symbol count"
  let changeOwner := emit b [(0x2f8+16*4+14, f.encode 14 2)]
  match readObjects changeOwner object with
  | .error "object outside defining section" => pure ()
  | _ => throw "accepted object outside its declared owner"

def main : IO Unit := do
  for arch in ["mips","mipsel"] do
    let name := "../tests/no-rpath-prebuild/no-rpath-" ++ arch
    match checkFile (← IO.FS.readBinFile name) with
    | .ok () => IO.println s!"{name}: ok"
    | .error e => throw <| IO.userError s!"{name}: {e}"
