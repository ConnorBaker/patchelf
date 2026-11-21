import Patchelf.Elf.ClassPathSlot
set_option linter.unusedSimpArgs false
namespace Patchelf.Elf.ClassView.SelectedOuter
def priorWorlds (v : View) (program : Nat → Slot → Nat) (use : ProgramTableUse) :
    Except String (List (Nat × List LoadPages × List Nat)) := do
  let rows := (List.range v.segments.size).map program
  let loads := rows.filter (fun p => p .kind == 1)
  let main := mainPhtAddress v.pht loads
  let mut worlds := []
  for page in [4096,8192,16384,32768,65536] do
    if !(loads.all fun p => p .address%page == p .offset%page) then continue
    let layers := loads.map (loadPages page)
    let dso := glibcPhtAddress v.pht rows layers
    let targets : List (Option Nat) := match use with
      | .linuxMain => [some main]
      | .glibcOpened => [dso]
      | .both => [some main,dso]
    let origins ← phtOrigins v.pht layers targets
    worlds := (page,layers,origins) :: worlds
  need (!worlds.isEmpty) "no supported page size for LOAD offsets"
  return worlds

theorem worlds_both (v : View) (program : Nat → Slot → Nat) :
    phtWorlds v program .both=priorWorlds v program .both := rfl
def priorroles (v : View) (bs : ByteArray)
    (linked : Bool := true) :
    Except String (List (Nat × List (Option (Nat × Nat) × Array (Nat × ByteArray)))) := do
  let f := v.format
  let p := fun i => f.field bs f.program (v.phBase i)
  let reference ← if linked && v.sections.any (·.kind == 6) then v.dynamicStrings bs else pure #[]
  let writes := ((List.range v.segments.size).map p).filterMap fun row =>
    if row .kind == 1 then some (row .flags &&& 2 != 0) else none
  let worlds ← priorWorlds v p .both
  worlds.mapM fun (page,layers,origins) => do
    -- Use the same last-LOAD and file/zero-fill classification for write access.
    let writable := layers.zipWith (fun layer allowed => {layer with readable := allowed}) writes
    let roles ← origins.mapM fun origin => do
      let extents := v.dynamicExtents bs origin
      if extents.isEmpty then
        need reference.isEmpty "MIPS runtime DYNAMIC is absent"
        return (none,#[])
      let (base,rows) ← v.readDynamicExtent bs (some layers) extents "expected one runtime DYNAMIC"
      let (_,pool) ← v.mappedPool bs layers rows
      let refs ← refStrings pool rows
      if linked then
        need (refs == reference) "MIPS mapped dynamic strings differ from linked strings"
      let debug := mipsDebugWord f base rows
      if let some (_,addr) := debug then
        need (addr % f.word == 0 && addr+f.word ≤ 256^f.word && (List.range f.word).all fun i =>
          match initialByte writable (addr+i) with
          | .missing => false
          | .zero => true
          | .file offset => offset < Layout.roundUp bs.size page) "MIPS mapped debugger word is not writable"
      return (debug,refs)
    return (page,roles)

def priorobjects (src : ByteArray) : Except String (List (Nat × List ObjectValue)) := do
  let v ← view src
  let os ← objectLocations v src
  let p := fun i => v.format.field src v.format.program (v.phBase i)
  (← priorWorlds v p .both).mapM fun (page,layers,_) => do
    return (page,← objectValues v src layers os)

def priorversions (src : ByteArray) := (do
  let v ← view src
  let linked ← PathVersionNeeds.sections src v
  let worlds ← priorWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let values ← worlds.mapM fun (page,layers,origins) => do
    let roles ← origins.mapM (MappedRequirements.readRole v src layers)
    return (page,roles.map (fun r => r.strings.filter fun (tag,_) => !pathTag tag),
      MappedRequirements.rolesMeaning v.format roles [])
  let residual ← mipsPathResidual v src (← v.section src ".dynamic") (← v.section src ".dynstr")
  return (linked,values,residual) : Except String _)

def priorRetain (src dst : ByteArray)
    (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray)) := none) : Except String Unit := do
  unless linuxMips32 src do return
  let old ← priorroles (← view src) src action.isNone
  let new ← priorroles (← view dst) dst action.isNone
  need (old.all fun (page,roles) => (new.lookup page).any fun actual =>
    match action with
    | some apply => actual == roles.map (fun (word,refs) => (word,apply refs))
    | none => actual.map Prod.fst == roles.map Prod.fst)
    (if action.isSome then "MIPS mapped removal or debugger operand differs" else "MIPS loader debugger operand changed")

theorem roles_eq (v : View) (s : ByteArray) (linked : Bool) : v.mipsRoles s linked=priorroles v s linked := by
  simp [View.mipsRoles,priorroles,View.worldValues,worlds_both,bind_assoc] <;> rfl
theorem objects_eq (s : ByteArray) : mipsPathObjects s=priorobjects s := by
  simp [mipsPathObjects,priorobjects,View.worldValues,worlds_both,bind_assoc]
theorem versions_eq (s : ByteArray) : mipsPathVersions s=priorversions s := by
  simp [mipsPathVersions,priorversions,View.worldValues,worlds_both,bind_assoc]
theorem retain_eq (s t : ByteArray) (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray))) :
    retainMipsRoles s t action=priorRetain s t action := by
  simp only [retainMipsRoles,priorRetain,roles_eq] <;> rfl
def selectedGrowth (source text : ByteArray) (tag : Nat) (place : ByteArray → Except String ByteArray) : Except String ByteArray := do
  let versions ← mipsPathVersions source
  let cleaned ← mipsPathSource (← view source) source false
  let out ← place cleaned
  let visible := (StringTable.findNullFrom text 0 0).getD text
  retainMipsRoles source out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
  need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
  need (versions == (← mipsPathVersions out)) "MIPS version or symbol meaning changed"
  retainRuntimeRelocations source out
  return out

def priorGrowth (source text : ByteArray) (tag : Nat) (place : ByteArray → Except String ByteArray) : Except String ByteArray := do
  let versions ← priorversions source
  let cleaned ← mipsPathSource (← view source) source false
  let out ← place cleaned
  let visible := (StringTable.findNullFrom text 0 0).getD text
  priorRetain source out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
  need ((← priorobjects source) == (← priorobjects out)) "MIPS initial object value changed"
  need (versions == (← priorversions out)) "MIPS version or symbol meaning changed"
  retainRuntimeRelocations source out
  return out

theorem growth_eq (s raw : ByteArray) (tag : Nat) (place : ByteArray → Except String ByteArray) :
    selectedGrowth s raw tag place=priorGrowth s raw tag place := by
  simp only [selectedGrowth,priorGrowth,versions_eq,objects_eq,retain_eq]
end Patchelf.Elf.ClassView.SelectedOuter
#print axioms Patchelf.Elf.ClassView.SelectedOuter.growth_eq
