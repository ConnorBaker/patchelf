import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedRequirements NeededReplacement StoredNeeded
def main (args : List String) : IO Unit := do
  let old :: newName :: files := args | throw (IO.userError "old new files")
  for p in files do
    let b ← IO.FS.readBinFile p
    let query : Except String _ := do
      let some s ← MappedRequirements.elect b | throw "not a registered i386 role"
      let a := s.view.linkedDefinitionArea b
      let v := s.roles.map fun r => (r.origin,r.pool.1,r.dynamic.2.any (fun t => verdefTag t.1))
      let result := spellingMaterials b old.toUTF8 newName.toUTF8 s
      let f := result.map fun (ws,rs) => (ws.map (fun (w : Span × ByteArray) => (w.1.pos,w.1.len,w.2.data.toList)),rs.map (fun (r : Span) => (r.pos,r.len)),decide (Licensed b ws rs))
      let signature := fun (ar : DefinitionArea) => (ar.index,ar.count,ar.table.pos,ar.strings.pos)
      return (v,a.map signature,(s.view.definitionArea b).map signature,f)
    IO.println s!"{p} {repr query}"
