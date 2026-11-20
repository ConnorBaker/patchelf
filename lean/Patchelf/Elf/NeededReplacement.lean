module

public import Patchelf.Elf.PoolGrowth
import Patchelf.Elf.Ops.ReplacePath
import Patchelf.Elf.ClassPathSlot
public import Patchelf.Elf.MappedRequirements
public import Patchelf.Elf.SectionNeeded
import Std.Data.HashMap.Basic

public section

namespace Patchelf.Elf.NeededReplacement

private abbrev Names := Std.HashMap ByteArray ByteArray

/-- A shared pool for the replacement names allocated during one operation. -/
private structure OutputPool where
  table : StringTable
  added : Std.HashMap ByteArray Nat := {}
  changed : Bool := false

private def isSuffix (old new : ByteArray) :=
  new.size ≤ old.size && old.extract (old.size-new.size) old.size == new

private def replaceRef (names : Names) (source : StringTable) (offset : Nat)
    (pool : OutputPool) (allowSuffix : Bool) (reuseExisting : Bool) : Except String (Nat × OutputPool) := do
  let some old := source.lookup offset
    | throw ("invalid string reference")
  let some target := names[old]? | return (offset, pool)
  if target == old then return (offset, pool)
  let pool := {pool with changed := true}
  if let some dest := pool.added[target]? then return (dest, pool)
  if allowSuffix && isSuffix old target then
    return (offset + old.size - target.size, pool)
  if reuseExisting then
    if let some dest := pool.table.findOffsetOf target then
      return (dest, pool)
  let dest := pool.table.bytes.size
  let table := (pool.table.appendPathBytes target).toTable
  return (dest, {pool with table, added := pool.added.insert target dest})

private def replaceVersions (names : Names) (e : ElfFile) (count dsIdx : Nat)
    (ds : StringTable) (pool : OutputPool) (reuseExisting : Bool) : Except String (ElfFile × OutputPool) := do
  if count == 0 then return (e, pool)
  let some i := e.verneedIdx | throw ("missing version needs")
  let some sec := e.sections[i]? | throw ("missing version needs")
  let link := sec.link.toNat
  let some (.strtab source) := e.contentAt (some link)
    | throw ("invalid version string table")
  let some raw := e.verneedRaw | throw ("invalid version needs")
  let shared := link == dsIdx
  let mut strings := if shared then pool else {table := source}
  let mut out := raw
  let mut pos := 0
  for _ in [:count] do
    if pos + 16 > raw.size then throw ("truncated version need")
    let old := Reader.readU32 raw (pos + 4)
    let (dest, next) ← replaceRef names (if shared then ds else source) old.toNat strings false reuseExisting
    strings := next
    if dest != old.toNat then
      if dest ≥ UInt32.size then throw ("version string offset overflow")
      out := Encoder.splice out (pos + 4) (Writer.writeU32 dest.toUInt32)
    let stride := Reader.readU32 raw (pos + 12)
    if stride == 0 then break
    pos := pos + stride.toNat
  let e := e.updateSectionContent i (.raw Layout.ShType.SHT_GNU_VERNEED (by decide) out)
  if shared then return (e, strings)
  let effects := {pool with
    changed := pool.changed || strings.changed}
  return (e.updateSectionContent link (.strtab strings.table), effects)

/-- Resolve DT_NEEDED and version-need filenames against their original, linked pools.
    A chain or cycle in the requested map is a single substitution at each occurrence. -/
private def allocate (e : ElfFile) (pairs : List StoredNeeded.Names) (reuseExisting : Bool := false) :
    Except String (Option ElfFile) := do
  if pairs.isEmpty then return none
  let some i := e.dynamicIdx | throw ("missing dynamic section")
  let some rows := e.dynamic | throw ("missing dynamic section")
  let some dsIdx := e.dynstrIdx | throw ("missing .dynstr")
  let some ds := e.dynstr | throw ("missing .dynstr")
  let names := Std.HashMap.ofList pairs
  let mut out := rows
  let mut pool : OutputPool := {table := ds}
  let mut count := 0
  for h : k in [:rows.size] do
    let row := rows[k]
    if row.tag == .null then break
    if row.tag.encode == 0x6fffffff then count := row.value.toNat
    if row.tag == .needed then
      let (dest, next) ← replaceRef names ds row.value.toNat pool true reuseExisting
      pool := next
      out := out.set! k {row with value := dest.toUInt64}
  let (e, finalPool) ← replaceVersions names (e.updateSectionContent i (.dynamic out)) count dsIdx ds pool reuseExisting
  if !finalPool.changed then return none
  let e := e.updateSectionContent dsIdx (.strtab finalPool.table)
  return some e

abbrev Observation := List StoredNeeded.Value × StoredNeeded.VersionRequirements

local instance : DecidableEq StoredNeeded.Auxiliary :=
  inferInstanceAs (DecidableEq (Nat × Nat × Nat × StoredNeeded.Names))

local instance : DecidableEq StoredNeeded.VersionRequirements :=
  inferInstanceAs (DecidableEq (List (Nat × List StoredNeeded.Auxiliary)))

structure Request where
  options : List StoredNeeded.Names
  hasRuntime : Bool
  wanted : Observation
  invalidate : Bool

/-- Compute the requested dual-view names and retain upstream's cache behavior for
    a change confined to suffix references of DT_NEEDED rows. -/
def request (src : ByteArray) (e : ElfFile) (pairs : List StoredNeeded.Names) : Except String (Option Request) := do
  let hasRuntime := e.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC)
  let (owners,versions) ← if hasRuntime then StoredNeeded.interpret src else SectionNeeded.interpret src
  let act := StoredNeeded.action pairs
  let names := owners.map act
  if names == owners then return none
  let invalidate := owners.any fun owner =>
    let next := act owner
    owner != next && (owner.1 || !isSuffix owner.2.1 next.2.1 || !isSuffix owner.2.2 next.2.2)
  return some ⟨pairs,hasRuntime,(names,versions),invalidate⟩

/-- Derive the additional read footprint from the source. The stored assignments
    must retain both program-table election and the mapped NOTE bytes it reads. -/
def foreignStored (src : ByteArray) (pairs : List StoredNeeded.Names) : Except String ByteArray := do
  let (_,frame) ← (StoredNeeded.noRuntimeCache src.size).run src
  return (← StoredNeeded.setFramed src pairs frame).val

theorem foreignStored_useful
    (absent : (StoredNeeded.noRuntimeCache src.size).run src = .ok ((),frame))
    (resources : StoredNeeded.Useful src pairs frame) :
    ∃ dst, foreignStored src pairs = .ok dst ∧ StoredNeeded.Effect src dst pairs ∧
      (StoredNeeded.noRuntimeCache dst.size).run dst = .ok ((),frame) := by
  obtain ⟨cert,run⟩ := StoredNeeded.framed_useful resources
  have framed := (StoredNeeded.noRuntimeCache src.size).replay (dst := cert.val) absent cert.property.2.1
  exact ⟨cert.val,by simp [foreignStored,absent,run,Bind.bind,Except.bind,pure,Except.pure],
    cert.property.1.2,by rwa [cert.property.2.2]⟩

/-- Check the actual interpreted result, including after cache removal and retained-section edits. -/
def checkObservation (hasRuntime : Bool) (wanted : Observation) (out : ByteArray) : Except String Unit := do
  let observed ← if hasRuntime then StoredNeeded.interpret out else SectionNeeded.interpret out
  unless observed = wanted do throw "replacement changes an elected dependency or version requirement"

def Request.check (r : Request) (out : ByteArray) := checkObservation r.hasRuntime r.wanted out

/-- The replacement may write a DYNAMIC index which is itself a relocation operand. -/
def retainForeignOperands (src dst : ByteArray) : Except String Unit := do
  if src == dst then return
  let v ← ClassView.view src
  if v.linuxI386 src then ClassView.retainRuntimeRelocations src dst

/-- Interpret the requested names in the source loader view too: a later LOAD can
    supply the string bytes from a different file page than the linked section. -/
def checkForeignNames (src dst : ByteArray) (pairs : List StoredNeeded.Names) : Except String Unit := do
  let v ← ClassView.view src
  if v.linuxI386 src then
    let expected := (← v.stringRoles src).map fun rows => rows.map fun (tag,name) =>
      (tag,if tag == 1 then (pairs.reverse.lookup name).getD name else name)
    unless (← (← ClassView.view dst).stringRoles dst) == expected do
      throw "mapped dependency names differ after replacement"

    MappedRequirements.check src dst pairs

/-- Reopen ordinary linked and mapped consumers after any extra provider-word edits. -/
def finishForeign (src candidate : ByteArray) (pairs : List StoredNeeded.Names) : Except String ByteArray := do
  match checkForeignNames src candidate pairs with
  | .ok () => return candidate
  | .error reason =>
    let fixed ← MappedRequirements.repair src candidate pairs
    if fixed == candidate then throw reason
    let original ← StoredNeeded.interpret candidate
    checkObservation true original fixed
    retainForeignOperands src fixed
    checkForeignNames src fixed pairs
    return fixed

/-- A spelling enters the realization only when the original ELF selects it.
    Each spelling throughout the file is substituted simultaneously. -/
def effectivePairs (pairs : List StoredNeeded.Names) (names : List ByteArray) :=
  names.eraseDups.filterMap fun old => do
    let wanted ← pairs.reverse.lookup old
    guard (old != wanted)
    return (old,wanted)

def activeForeignPairs (src : ByteArray) (v : ClassView.View) (owners : List StoredNeeded.Value)
    (pairs : List StoredNeeded.Names) : Except String (List StoredNeeded.Names) := do
  let direct := (← v.stringRoles src).flatMap fun rows =>
    rows.toList.filterMap fun (tag,name) => if tag == 1 then some name else none
  let versioned := (← MappedRequirements.roles v src).flatMap (List.map (·.provider))
  return effectivePairs pairs (direct ++ versioned ++ owners.flatMap fun (_,a,b) => [a,b])

/-- A uniquely selected i386 dependency without a stored target can share the
    fitting string writer and its operand-preserving pool placement. -/
def foreignReplace (src : ByteArray) (pairs : List StoredNeeded.Names) (page : Nat) : Except String ByteArray := do
  let stored := do
    let bytes ← foreignStored src pairs
    retainForeignOperands src bytes
    finishForeign src bytes pairs
  match stored with
  | .ok bytes => return bytes
  | .error reason =>
    let v ← ClassView.view src
    unless v.linuxI386 src do throw reason
    let _ ← (StoredNeeded.noRuntimeCache src.size).run src
    let (owners, versions) ← StoredNeeded.interpret src
    let active ← if pairs.length == 1 then pure pairs else activeForeignPairs src v owners pairs
    if active.isEmpty then
      checkObservation true (owners.map (StoredNeeded.action pairs),versions) src
      checkForeignNames src src pairs
      return src
    let [(old,name)] := active | throw reason
    let out ← ClassView.replaceSlot src name false page (some old)
    checkObservation true (owners.map (StoredNeeded.action pairs), versions) out
    ClassView.retainRuntimeRelocations src out
    finishForeign src out pairs

/-- A stored realization retains priority whenever its elected operands are unchanged. -/
theorem foreignReplace_stored (h : foreignStored src pairs = .ok out)
    (retained : retainForeignOperands src out = .ok ())
    (names : checkForeignNames src out pairs = .ok ()) :
    foreignReplace src pairs page = .ok out := by
  simp [foreignReplace,finishForeign,h,retained,names,Bind.bind,Except.bind,pure,Except.pure]

/-- Stored indices are source-qualified. A newly allocating layout must pass the same
    runtime and section interpretation before its bytes may be published. -/
def Request.apply (r : Request) (src : ByteArray) (e : ElfFile) (pageSize : Option Nat)
    (reuseExisting := false) : Except String ByteArray := do
  let stored := if r.hasRuntime then StoredNeeded.set src r.options
    else .error "section-only replacement requires a linked-table plan"
  let out ← match stored with
    | .ok certified => pure certified.val
    | .error reason => do
      let some target ← allocate e r.options reuseExisting | throw reason
      pure (encodeEditWith pageSize e target)
  r.check out
  return out

/-- The public stored path passes the same postcondition checked on an allocating
    fallback. The preconditions concern only the input and the requested observation. -/
theorem Request.stored_success {r : Request} {src : ByteArray}
    (runtime : r.hasRuntime = true)
    (seen : StoredNeeded.interpret src = .ok (owners,versions))
    (wanted : r.wanted = (owners.map (StoredNeeded.action r.options),versions))
    (h : StoredNeeded.Useful src r.options) (e : ElfFile) (page : Option Nat) (reuse : Bool) :
    ∃ out, r.apply src e page reuse = .ok out ∧ StoredNeeded.interpret out = .ok r.wanted := by
  obtain ⟨cert,run⟩ := StoredNeeded.useful h
  obtain ⟨old,aux,source,target⟩ := cert.property.2
  rw [seen] at source
  cases source
  rw [← wanted] at target
  exact ⟨cert.val,by simp [Request.apply,runtime,run,Request.check,checkObservation,target,Bind.bind,Except.bind,pure,Except.pure],target⟩

end Patchelf.Elf.NeededReplacement
