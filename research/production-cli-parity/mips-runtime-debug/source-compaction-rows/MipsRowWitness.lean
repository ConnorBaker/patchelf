import MipsRowPrefix
namespace Patchelf.Elf.ClassView.CompactExample
open StoredNeeded

/-- Elect the original linked table and each distinct (table,pool) pair reached through
    a loader program-table origin, in removeMappedMips order. -/
def selected (v : View) (src : ByteArray) : Except String (List DynamicStringRole × List Span) := do
  let dyn ← v.section src ".dynamic"
  let some pool := v.sections[dyn.link]? | throw "missing linked string table"
  need (dyn.kind == 6 && pool.kind == 3) "expected a linked DYNAMIC and string table"
  let mut roles := [DynamicStringRole.mk dyn.file (← v.format.rows src dyn.file) pool.file]
  let mut reads := v.compactionReads dyn
  let program := fun i => v.format.field src v.format.program (v.phBase i)
  for (_,layers,origins) in ← phtWorlds v program .both do
    for origin in origins do
      reads := ⟨origin,v.pht.len⟩ :: reads
      let (addr,rows) ← v.mappedDynamic src layers origin
      let table ← v.runtimeOrigin (some layers) src addr ((rows.size+1)*v.format.dynamic.size)
      let (addr,strs) ← v.mappedPool src layers rows
      let pool ← v.runtimeOrigin (some layers) src addr strs.size
      unless roles.any (fun r => r.table == table && r.pool == pool) do
        roles := ⟨table,rows,pool⟩ :: roles
  return (roles,reads)

def keep (src : ByteArray) (names : List ByteArray) (paths : Bool) (r : DynamicStringRole)
    (row : Nat × Nat) : Bool :=
  keepDynamicRef names paths row.1 (fun _ => ((StringTable.mk (r.pool.bytes src)).lookup row.2).getD {})

def planned (v : View) (src : ByteArray) (names : List ByteArray) (paths : Bool)
    (roles : List DynamicStringRole) (reads : List Span) : Except String (Words × List Span) := do
  let mut ws := []
  let mut kept := reads
  for role in roles do
    let _ ← refStrings (role.pool.bytes src) role.rows
    ws := (← DynamicRows.assignments src v.format ⟨role.table,role.rows⟩ (keep src names paths role)) ++ ws
    kept := role.pool :: kept
  return (ws,kept.eraseDups)

open CompactProof

def certifyRole (src : ByteArray) (f : Format) (ws : Words) {reads : List Span}
    (lic : Licensed src ws reads) (r : DynamicStringRole) (names : List ByteArray) (paths : Bool) :
    Except String {wanted : Array DynRow // f.rows (emit src ws) r.table = .ok wanted} := do
  let wanted := wantedRows f r.rows (keep src names paths r)
  let ⟨h⟩ ← qualify src ws f r.table wanted
  return ⟨wanted,h.read lic⟩

def witness (src : ByteArray) (names : List ByteArray) (paths : Bool) :
    Except String (ByteArray × List (Nat × Nat × Nat × Nat × List (Nat × Nat))) := do
  let v ← view src
  let (roles,base) ← selected v src
  let (ws,reads) ← planned v src names paths roles base
  if h : Licensed src ws reads then
    let reports ← roles.mapM fun r => do
      let q ← certifyRole src v.format ws h r names paths
      let moved := q.val.toList.zipIdx.filterMap fun (entry,i) =>
        if entry.1 == 0x70000035 then some (i,entry.2) else none
      return (r.table.pos,r.pool.pos,r.rows.size,q.val.size,moved)
    return (emit src ws,reports)
  throw "source assignments fail the production licence"

end Patchelf.Elf.ClassView.CompactExample

open Patchelf.Elf.ClassView
/-- Deliberately omit the relative operand correction. Only moved relative slots
    distinguish this row list from the intended one. This probe reads the source. -/
private def stale (src : ByteArray) : Except String (List (Nat × Bool)) := do
  let v ← view src
  let names := ["libfoo.so".toUTF8]
  let (roles,base) ← CompactExample.selected v src
  let (words,_) ← CompactExample.planned v src names false roles base
  return roles.map fun role =>
    let raw := role.rows.filter (CompactExample.keep src names false role)
    (role.table.pos,(CompactProof.qualify src words v.format role.table raw).isOk)

def main (args : List String) : IO Unit := do
  let [input,out] := args | throw (IO.userError "expected input output")
  let src ← IO.FS.readBinFile input
  let (dst,roles) ← IO.ofExcept (CompactExample.witness src ["libfoo.so".toUTF8] false)
  let actual ← IO.ofExcept (removeMappedMips src ["libfoo.so".toUTF8] false)
  unless actual == dst do throw (IO.userError "production removal disagrees with source plan")
  IO.println (repr roles)
  let unchanged ← IO.ofExcept (stale src)
  IO.println (repr unchanged)
  IO.FS.writeBinFile out dst
