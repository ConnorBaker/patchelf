import LinkedMeaning
open Patchelf Elf ClassView PoolAppend
private def check (src raw : ByteArray) (tag : Nat) : Except String (Nat × Array (Nat × (List UInt8))) := do
  let o ← original src raw
  let q ← o.prepare tag 4096
  let s ← q.observe o
  let _ ← q.finishedNames o s
  let p := q.stage.model o
  let actual ← insertDynamicString src raw tag false none 4096 false
  need (actual == p.out) "public lower differs from projected buffer"
  let v ← view actual
  let expected := q.refs.push (tag,InterpSection.visible raw)
  let linked ← v.dynamicStrings actual
  need (linked == expected && (← runtimeStrings v actual) == expected) "reopened refs differ"
  need ((← requestedCString actual (o.move.file.pos+o.pool.file.len) raw) == InterpSection.visible raw)
    "counted read differs"
  return (actual.size,linked.map fun (k,b) => (k,b.data.toList))
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    for tag in [15,29] do
      for raw in ["$ORIGIN/libs".toUTF8, ⟨#[0,255,65]⟩, ⟨#[65,0,255]⟩, ⟨#[255]⟩, ByteArray.empty] do
        IO.println s!"{path} {tag} {repr raw.data.toList} {repr (check src raw tag)}"
