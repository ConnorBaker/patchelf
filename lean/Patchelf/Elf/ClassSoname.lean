module
public import Patchelf.Elf.ClassPlacement
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView

/-- Absence and a present empty name differ; the last SONAME is effective. -/
def sonameMeaning (rows : Array (Nat × ByteArray)) : Option ByteArray :=
  (lastTag? rows Prod.fst 14).map Prod.snd

def sonameRequest (rows : Array (Nat × ByteArray)) (text : ByteArray) : Array (Nat × ByteArray) :=
  (setLastString? rows 14 text).getD (#[(14,text)] ++ rows)

/-- Each source table keeps the pool selected by its own consumer. -/
abbrev SonameRole := DynamicStringRole

def sonameRoles (v : View) (input : ByteArray) : Except String (List SonameRole) := do
  need ((v.i386Pages input).isNone) "SONAME storage reuse requires direct runtime mapping"
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  need (v.sections[dyn.link]? == some pool) "linked SONAME pool differs"
  let rows ← v.format.rows input dyn.file
  let runtime ← v.directStringRole input "runtime DYNAMIC origin differs" "runtime string coordinate" "missing runtime coordinate"
  return [⟨dyn.file,rows,pool.file⟩,runtime]

/-- Source-only row assignments are licensed against all other owned readers.
    Distinct consumers may select distinct stored occurrences of the same text. -/
def storedStringRow (v : View) (input text : ByteArray) (tag : Nat) (prepend : Bool := false) : Except String ByteArray := do
  need ([1,14,15,29].contains tag && (tag != 1 || prepend)) "unsupported stored string role"
  let roles ← sonameRoles v input
  let dyn ← v.section input ".dynamic"
  let f := v.format
  let mut words : StoredNeeded.Words := []
  for role in roles do
    let some dest := (StringTable.mk (role.pool.bytes input)).findOffsetOf text
      | throw "SONAME spelling not stored"
    let selected := if prepend then none else lastTag? (Array.range role.rows.size) (fun i => role.rows[i]!.1) tag
    let slot ← if let some i := selected then pure i else do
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

/-- A split named table can elect the runtime bytes only when its complete
    non-SONAME rows and linked pool already have the same source interpretation.
    Rebinding is one licensed section-header field, not a new dynamic backend. -/
def sonameAllocationSource (v : View) (input : ByteArray) : Except String ByteArray := do
  let roles ← sonameRoles v input
  let [linked,runtime] := roles | throw "missing SONAME source roles"
  if linked.table == runtime.table && linked.pool == runtime.pool then return input
  let dyn ← v.section input ".dynamic"
  let i ← uniqueIndex v.sections (· == dyn) "linked DYNAMIC owner"
  let pi ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let f := v.format
  let p := f.field input f.program (v.phBase pi)
  need (dyn.addr == p .address && dyn.file.len == p .fileSize &&
    p .fileSize == p .memorySize && linked.pool == runtime.pool)
    "split SONAME source geometry differs"
  let nonname := fun rows => rows.map fun (tag,value) => (tag,if tag == 14 then 0 else value)
  need ((linked.rows.filter (fun r => r.1 == 14)).size ≤ 1 &&
    nonname linked.rows == nonname runtime.rows)
    "split SONAME source rows differ"
  let linkedRefs ← refStrings (linked.pool.bytes input) linked.rows
  let runtimeRefs ← refStrings (runtime.pool.bytes input) runtime.rows
  need (linkedRefs.filter (fun r => r.1 != 14) == runtimeRefs.filter (fun r => r.1 != 14))
    "split SONAME retained names differ"
  let cell := f.sectionTable.locate .offset (v.shBase i)
  need (v.sht.pos ≤ cell.pos && cell.pos+cell.len ≤ v.sht.pos+v.sht.len)
    "DYNAMIC offset field outside section table"
  let proposed ← f.put input f.sectionTable (v.shBase i) .offset runtime.table.pos
  let reads := [v.ehdr,v.pht,⟨v.sht.pos,cell.pos-v.sht.pos⟩,
      ⟨cell.pos+cell.len,v.sht.pos+v.sht.len-(cell.pos+cell.len)⟩] ++
    (v.sections.toList.filter (·.kind != 8)).map (·.file) ++ v.segments.toList.map (·.file)
  DynamicRows.write input [(cell,cell.bytes proposed)] reads

/-- Shared SONAME command, observing both linking and runtime roles. The existing
    allocator retains its explicit common-owner profile for new spellings.
    `reserve` is unreferenced placement resource for a following grouped command;
    it does not change the requested SONAME interpretation. -/
def setClassSoname (input text : ByteArray) (pageSize : Nat) (keepOld : Bool) (reserve : ByteArray := {}) : Except String ByteArray := do
  let v ← view input
  if v.objType != 3 then return input
  let some visible := (StringTable.mk (text.push 0)).lookup 0 | throw "invalid SONAME text"
  let before ← v.stringRoles input
  if reserve.isEmpty && before.all (fun rows => sonameMeaning rows == some text) then return input
  let expected := before.map (sonameRequest · visible)
  let out ← match (if reserve.isEmpty then storedStringRow v input text 14 else .error "joint allocation requested") with
    | .ok out => pure out
    | .error _ => do
      let source ← sonameAllocationSource v input
      let fresh ← view source
      let refs ← fresh.dynamicStrings source
      need ((← fresh.stringRoles source).all (· == refs)) "SONAME allocation requires common source meanings"
      let present := (sonameMeaning refs).isSome
      let payload := if reserve.isEmpty then text else text.push 0 ++ reserve
      insertDynamicString source payload 14 (!present) none pageSize keepOld false none false present
  let target ← view out
  need ((← target.stringRoles out) == expected) "SONAME role readback differs"
  retainRuntimeRelocations input out
  return out
end Patchelf.Elf.ClassView
