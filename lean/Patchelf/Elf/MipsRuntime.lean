module
public import Patchelf.Elf.ClassCacheNotes
public import Patchelf.Elf.ClassNeeded

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- A relative entry denotes an address in the image. The absolute alternative
    denotes its literal pointer. glibc gives a present relative tag priority. -/
def mipsDebugWord (f : Format) (base : Nat) (rows : Array (Nat × Nat)) : Option (Nat × Nat) :=
  (lastTag? (Array.range rows.size) (fun i => rows[i]!.1) 0x70000035).map (fun i =>
    (0x70000035,(base+i*f.dynamic.size+rows[i]!.2)%256^f.word)) |>.orElse fun _ =>
    lastTag? rows Prod.fst 0x70000016

/-- Read each loader role's debugger operand and ordered dynamic strings.
    Commands defined on the linked view require agreement with that view. -/
def View.mipsRoles (v : View) (bs : ByteArray)
    (linked : Bool := true) :
    Except String (List (Nat × List (Option (Nat × Nat) × Array (Nat × ByteArray)))) := do
  let f := v.format
  let p := fun i => f.field bs f.program (v.phBase i)
  let reference ← if linked && v.sections.any (·.kind == 6) then v.dynamicStrings bs else pure #[]
  let writes := ((List.range v.segments.size).map p).filterMap fun row =>
    if row .kind == 1 then some (row .flags &&& 2 != 0) else none
  v.worldValues bs .both fun page layers origins => do
    -- Use the same last-LOAD and file/zero-fill classification for write access.
    let writable := layers.zipWith (fun layer allowed => {layer with readable := allowed}) writes
    origins.mapM fun origin => do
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

def linuxMips32 (src : ByteArray) : Bool :=
  let f := Format.mk false (src[5]? == some 2)
  src[4]? == some 1 && (src[7]? == some 0 || src[7]? == some 3) &&
    f.field src f.header 0 .machine == 8

/-- Each runtime view selects its own contiguous source table and string pool.
    All row equations are solved together, including shared byte origins. -/
structure MipsRemoval.SourcePlan where
  linked : Array (Nat × ByteArray)
  words : StoredNeeded.Words
  reads : List Span

/-- Elect original linked and loaded string-table bindings. The consumer selects
    the observed table length and any additional reads in the same mapping. -/
def View.mipsTables (v : View) (src : ByteArray) (dyn pool : Section)
    (support : List LoadPages → Array (Nat × Nat) → Nat → Except String (Nat × List Span)) := do
  let mut roles : List DynamicStringRole := [⟨dyn.file,← v.format.rows src dyn.file,pool.file⟩]
  let mut reads := v.compactionReads dyn
  let p := fun i => v.format.field src v.format.program (v.phBase i)
  for (_,layers,origins) in ← phtWorlds v p .both do
    for origin in origins do
      reads := ⟨origin,v.pht.len⟩ :: reads
      let spans := v.dynamicExtents src origin
      let (addr,rows) ← v.readDynamicExtent src (some layers) spans "expected one runtime DYNAMIC"
      let (length,more) ← support layers rows (spans[0]?.elim 0 (·.len))
      let table ← v.runtimeOrigin (some layers) src addr length
      reads := more ++ reads
      let (text,bytes) ← v.mappedPool src layers rows
      let strs ← v.runtimeOrigin (some layers) src text bytes.size
      unless roles.any (fun r => r.table == table && r.pool == strs) do roles := ⟨table,rows,strs⟩ :: roles
  return (roles,reads)

def MipsRemoval.prepare (src : ByteArray) (names : List ByteArray) (paths : Bool) : Except String MipsRemoval.SourcePlan := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let some pool := v.sections[dyn.link]? | throw "missing linked string table"
  need (dyn.kind == 6 && pool.kind == 3) "expected a linked DYNAMIC and string table"
  let linked ← v.dynamicStrings src
  let (roles,frame) ← v.mipsTables src dyn pool fun _ rows _ =>
    pure ((rows.size+1)*v.format.dynamic.size,[])
  let mut reads := frame
  let mut words : StoredNeeded.Words := []
  for r in roles do
    let _ ← refStrings (r.pool.bytes src) r.rows
    words := (← neededAssignments src v.format r names paths) ++ words
    reads := r.pool :: reads
  return ⟨linked,words,reads.eraseDups⟩

def removeMappedMips (src : ByteArray) (names : List ByteArray) (paths : Bool) : Except String ByteArray := do
  let plan ← MipsRemoval.prepare src names paths
  let out ← DynamicRows.write src plan.words plan.reads
  need ((← (← view out).dynamicStrings out) == keptDynamicStrings names paths plan.linked) "linked MIPS removal differs"
  return out

def retainMipsRoles (src dst : ByteArray)
    (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray)) := none) : Except String Unit := do
  unless linuxMips32 src do return
  let old ← (← view src).mipsRoles src action.isNone
  let new ← (← view dst).mipsRoles dst action.isNone
  need (old.all fun (page,roles) => (new.lookup page).any fun actual =>
    match action with
    | some apply => actual == roles.map (fun (word,refs) => (word,apply refs))
    | none => actual.map Prod.fst == roles.map Prod.fst)
    (if action.isSome then "MIPS mapped removal or debugger operand differs" else "MIPS loader debugger operand changed")

/-- Preserve the ordinary layout when it satisfies the MIPS consumers. -/
def removeMipsOrPrimary (input : ByteArray) (libs : List ByteArray) (paths : Bool) :
    Except String ByteArray := do
  if let .ok out := removeDynamicStringsBytes input libs paths then
    if (retainMipsRoles input out (some (keptDynamicStrings libs paths))).isOk then return out
  let out ← removeMappedMips input libs paths
  retainRuntimeRelocations input out
  return out

end Patchelf.Elf.ClassView
