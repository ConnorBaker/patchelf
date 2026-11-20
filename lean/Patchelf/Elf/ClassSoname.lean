module
public import Patchelf.Elf.ClassPlacement
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView

/-- Absence and a present empty name differ; the last SONAME is effective. -/
def sonameMeaning (rows : Array (Nat × ByteArray)) : Option ByteArray :=
  ((rows.filter (fun r => r.1 == 14)).back?).map Prod.snd

def sonameRequest (rows : Array (Nat × ByteArray)) (text : ByteArray) : Array (Nat × ByteArray) :=
  if (sonameMeaning rows).isNone then #[(14,text)] ++ rows
  else rows.mapIdx fun i r =>
    if r.1 == 14 && (rows.extract (i+1) rows.size).all (fun r => r.1 != 14)
    then (14,text) else r

/-- Each source table keeps the pool selected by its own consumer. -/
structure SonameRole where
  table : Span
  rows : Array (Nat × Nat)
  pool : Span

def sonameRoles (v : View) (input : ByteArray) : Except String (List SonameRole) := do
  need ((v.i386Pages input).isNone) "SONAME storage reuse requires direct runtime mapping"
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  need (v.sections[dyn.link]? == some pool) "linked SONAME pool differs"
  let rows ← v.format.rows input dyn.file
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let p := v.format.field input v.format.program (v.phBase i)
  let table ← v.backing input (p .address) (p .fileSize)
  need (table.pos == p .offset) "runtime DYNAMIC origin differs"
  let runtime ← v.format.rows input table
  let field : Nat → Except String Nat := fun tag => do
    let i ← uniqueIndex runtime (fun r => r.1 == tag) "runtime string coordinate"
    let some row := runtime[i]? | throw "missing runtime coordinate"
    pure row.2
  let strings ← v.backing input (← field 5) (← field 10)
  return [⟨dyn.file,rows,pool.file⟩,⟨table,runtime,strings⟩]

/-- Source-only row assignments are licensed against all other owned readers.
    Distinct consumers may select distinct stored occurrences of the same text. -/
def storedStringRow (v : View) (input text : ByteArray) (tag : Nat) : Except String ByteArray := do
  need ([14,15,29].contains tag) "unsupported stored string role"
  let roles ← sonameRoles v input
  let dyn ← v.section input ".dynamic"
  let f := v.format
  let mut words : StoredNeeded.Words := []
  for role in roles do
    let some dest := (StringTable.mk (role.pool.bytes input)).findOffsetOf text
      | throw "SONAME spelling not stored"
    let ids := (Array.range role.rows.size).filter fun i => role.rows[i]!.1 == tag
    let slot ← if let some i := ids.back? then pure i else do
      f.checkSpare input role.table role.rows.size
      for i in [:role.rows.size] do
        let mut bytes := (Span.mk (role.table.pos+i*f.dynamic.size) f.dynamic.size).bytes input
        if role.rows[i]!.1 == 0x70000035 then
          bytes ← f.put bytes f.dynamic 0 .value ((role.rows[i]!.2+256^f.word-f.dynamic.size)%256^f.word)
        words := (⟨role.table.pos+(i+1)*f.dynamic.size,f.dynamic.size⟩,bytes)::words
      pure 0
    let pos := role.table.pos+slot*f.dynamic.size
    let bytes ← f.put ((Span.mk pos f.dynamic.size).bytes input) f.dynamic 0 .tag tag
    let bytes ← f.put bytes f.dynamic 0 .value dest
    words := (⟨pos,f.dynamic.size⟩,bytes)::words
  let reads := [v.ehdr,v.pht,v.sht] ++ roles.map (·.pool) ++
    (v.sections.toList.filter (fun s => s.kind != 8 && s != dyn)).map (·.file) ++
    (v.segments.toList.filter (fun p => p.kind != 1 && p.kind != 2 && p.kind != 0x6474e552)).map (·.file)
  DynamicRows.write input words reads

/-- Shared SONAME command, observing both linking and runtime roles. The existing
    allocator retains its explicit common-owner profile for new spellings.
    `reserve` is unreferenced placement resource for a following grouped command;
    it does not change the requested SONAME interpretation. -/
def setClassSoname (input text : ByteArray) (pageSize : Nat) (keepOld : Bool) (reserve : ByteArray := {}) : Except String ByteArray := do
  let v ← view input
  if v.objType != 3 then return input
  let some text := (StringTable.mk (text.push 0)).lookup 0 | throw "invalid SONAME text"
  let before ← v.stringRoles input
  if before.all (fun rows => sonameMeaning rows == some text) then return input
  let expected := before.map (sonameRequest · text)
  let out ← match (if reserve.isEmpty then storedStringRow v input text 14 else .error "joint allocation requested") with
    | .ok out => pure out
    | .error _ => do
      let refs ← v.dynamicStrings input
      need (before.all (· == refs)) "SONAME allocation requires common source meanings"
      let present := (sonameMeaning refs).isSome
      let payload := if reserve.isEmpty then text else text.push 0 ++ reserve
      insertDynamicString input payload 14 (!present) none pageSize keepOld false none false present
  let target ← view out
  need ((← target.stringRoles out) == expected) "SONAME role readback differs"
  retainRuntimeRelocations input out
  return out
end Patchelf.Elf.ClassView
