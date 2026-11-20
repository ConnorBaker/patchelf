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
