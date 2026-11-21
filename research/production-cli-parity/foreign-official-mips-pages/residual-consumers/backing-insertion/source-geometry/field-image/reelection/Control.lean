import Witness
open Patchelf Elf ClassView Fields
private def fromWords : (ws : List PlacementWrite) → Option {es : List Assignment // ws=es.map Assignment.write}
  | [] => some ⟨[],rfl⟩
  | .copy .. :: _ => none
  | .word s b k v :: ws => do
    let ⟨es,h⟩ ← fromWords ws
    return ⟨⟨s,b,k,v⟩::es,congrArg (PlacementWrite.word s b k v :: ·) h⟩

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "MIPS original")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let request := "/nonexistent:$ORIGIN/libs".toUTF8
  let .placed p _ ← IO.ofExcept (prepareInsertion src request 15 false none 4096 false true none false false true) |
    throw (IO.userError "no source placement")
  let #[m] := p.moves | throw (IO.userError "multiple moves")
  let names := v.format.sectionTable.locate .offset (v.shBase v.names)
  for watch in [("section header origin",v.format.header.locate .shoff 0),("section-name file origin",names)] do
    let ws := p.operations.writes.filter fun x => match x with
      | .word s b k _ => let q := s.locate k b; !(q.pos==watch.2.pos && q.len==watch.2.len)
      | .copy .. => true
    let altered := {p with operations:={p.operations with writes:=ws}}
    let some ⟨es,_⟩ := fromWords ws.toList | throw (IO.userError "expected words")
    let gate := do
      let _ ← Columns.geometry v altered m es
      let _ ← Columns.originalNames v altered m es
      return ()
    let out ← IO.ofExcept altered.emit
    let w ← IO.ofExcept (view out)
    let actual := w.dynamicStrings out
    let runtime := runtimeStrings w out
    IO.println (watch.1,ws.size,p.operations.writes.size-ws.size,reprStr gate,actual.isOk,runtime.isOk)
