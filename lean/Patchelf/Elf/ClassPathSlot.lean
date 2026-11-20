module

public import Patchelf.Elf.ClassPlacement
public import Patchelf.Elf.Ops.ReplacePath

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- The fitting replacement profile checks every physical DYNAMIC string owner
    and every linked symbol name. Unknown linked users
    require the allocating writer or another interpretation of their references. -/
def replaceSlot (input : ByteArray) (text : ByteArray) (force : Bool) : Except String ByteArray := do
  let v ← view input
  let f := v.format
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "string pool"
  let dy ← uniqueIndex v.sections (· == dyn) "DYNAMIC"
  let physical := f.dynamic
  let count := dyn.file.len / physical.size
  let row := fun i => f.field input physical (dyn.file.pos+i*physical.size)
  let active ← f.rows input dyn.file
  let i ← uniqueIndex active (fun (k,_) => k == 15 || k == 29) "active search path"
  let oldTag := row i .tag
  let tag := if force then 15 else 29
  let start := row i .value
  let strings := pool.file.bytes input
  let some old := (StringTable.mk strings).lookup start | throw "invalid original path"
  if old == text && oldTag == tag then return input
  need (oldTag == tag) "path-tag conversion requires the dynamic table writer"
  need (!(v.section input ".note.nixos.ldcache").isOk) "cache invalidation required"
  need (dyn.link == ds && ds != v.names && (← v.backing input pool.addr pool.file.len) == pool.file)
    "string pool ownership differs"
  let refs ← v.dynamicStrings input
  need ((← runtimeStrings v input) == refs) "source dynamic meanings differ"
  need (start > 0 && text.size ≤ old.size) "path replacement requires allocation"
  let stop := start+old.size
  let lo := occurrenceStart strings start
  let hits := fun n => lo ≤ n && n ≤ stop
  let machine := f.field input f.header 0 .machine
  let defs ← if v.sections.any (·.kind == 0x6ffffffd) then do
    let observed ← v.versionDefinitions input
    need (!observed.names.any fun (off,_) => hits off) "shared version-definition name"
    pure (some observed)
  else pure none
  for (code,value) in active do
    if code == 6 then
      let ix ← uniqueIndex v.sections (fun s => s.kind == 11) "dynamic symbol table"
      let some syms := v.sections[ix]? | throw "symbol section index"
      need (syms.link == ds && syms.addr == value && (← v.backing input value syms.file.len) == syms.file)
        "runtime symbol owner differs"
    need (code != 0x6ffffffe && (!verdefTag code || defs.isSome)) "version-table observers require allocating writer"
  for j in [:count] do
    if j != i then
      let code := row j .tag
      if code == 1 || code == 14 || code == 15 || code == 29 then
        need (!hits (row j .value)) "shared dynamic string"
      else
        need (knownPathConsumerFor machine (DynTag.decodeU64 code.toUInt64) ||
          (verdefTag code && defs.isSome && j < active.size)) "unknown dynamic consumer"
  for j in [:v.sections.size] do
    let some s := v.sections[j]? | throw "section index"
    if s.link == ds && j != dy then
      if defs.any (·.index == j) then continue
      need (s.kind == 2 || s.kind == 11) "uninterpreted linked string consumer"
      let schema := f.symbol
      need (s.file.len % schema.size == 0) "partial symbol table"
      for k in [:s.file.len/schema.size] do
        need (!hits (f.field input schema (s.file.pos+k*schema.size) .name)) "shared symbol name"
  let window : Span := ⟨pool.file.pos+start,old.size+1⟩
  need (!window.overlaps v.ehdr && !window.overlaps v.sht && !window.overlaps v.pht &&
    v.exclusive window (some pool)) "path overlaps retained data"
  let out := rewritePathRange input window.pos (window.pos+old.size) text
  let target ← view out
  let value ← requestedCString out window.pos text
  let expected := refs.map fun (key,val) => (key,if key == oldTag then value else val)
  need ((← target.dynamicStrings out) == expected && (← runtimeStrings target out) == expected)
    "replacement readback differs"
  if let some source := defs then
    need (source.retained (← target.versionDefinitions out)) "version-definition readback differs"
  return out

def setClassPath (input : ByteArray) (text : ByteArray) (force : Bool)
    (interp : Option ByteArray) (page : Nat) (keepOld : Bool) : Except String ByteArray := do
  let v ← view input
  let refs ← v.dynamicStrings input
  if refs.any (fun (t,_) => t == 15 || t == 29) then
    let source ← match interp with
      | some ip => if ip.isEmpty then pure input else v.setInterpreter input ip
      | none => pure input
    replaceSlot source text force
  else insertPath input text force interp page keepOld

end Patchelf.Elf.ClassView
