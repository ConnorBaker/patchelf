module
public import Patchelf.Elf.ClassPlacement
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView

structure RemovalSource where
  view : View
  linked : Section
  tables : Array DynamicRows.Table
  runtime : Array (Nat × Array (Nat × ByteArray))

/-- Elect all source views before assigning any output byte. -/
def removalSource (input : ByteArray) : Except String RemovalSource := do
  let v ← view input
  let f := v.format
  let dyn ← v.section input ".dynamic"
  let linked ← f.rows input dyn.file
  let mut tables : Array DynamicRows.Table := #[⟨dyn.file,linked⟩]
  let mut runtime : Array (Nat × Array (Nat × ByteArray)) := #[]
  if let some layers := v.i386Pages input then
    for origin in ← v.i386ProgramOrigins input layers do
      let (addr,rows) ← v.mappedDynamic input layers origin
      let span ← v.runtimeOrigin (some layers) input addr ((rows.size+1)*f.dynamic.size)
      need ((← f.rows input span) == rows) "source runtime row origin differs"
      let (_,pool) ← v.mappedPool input layers rows
      let refs ← refStrings pool rows
      tables := tables.push ⟨span,rows⟩
      runtime := runtime.push (origin,refs.filter (fun r => r.1 != 15 && r.1 != 29))
  else
    need ((← runtimeStrings v input) == (← v.dynamicStrings input)) "source runtime string meanings differ"
  return ⟨v,dyn,tables,runtime⟩

def RemovalSource.assignments (source : RemovalSource) (input : ByteArray) : Except String StoredNeeded.Words := do
  let mut words := []
  for t in source.tables do words := words ++ (← DynamicRows.assignments input source.view.format t)
  return words

def View.compactionReads (v : View) (dyn : Section) : List Span :=
  [v.ehdr,v.pht,v.sht] ++
    (v.sections.toList.filter (fun s => s != dyn && s.kind != 8)).map (·.file) ++
    (v.segments.toList.filter (fun p => p.kind != 1 && p.kind != 2 && p.kind != 0x6474e552)).map (·.file)

def RemovalSource.protected (source : RemovalSource) := source.view.compactionReads source.linked

def RemovalSource.compact (source : RemovalSource) (input : ByteArray) : Except String ByteArray := do
  let words ← source.assignments input
  DynamicRows.write input words source.protected

/-- Only source reads, source-copy assignments and byte compatibility occur here. -/
structure RemovalResources (source : RemovalSource) (input : ByteArray) where
  words : StoredNeeded.Words
  assigned : source.assignments input = .ok words
  licensed : StoredNeeded.Licensed input words source.protected

theorem compact_useful (resources : RemovalResources source input) :
    source.compact input = .ok (StoredNeeded.emit input resources.words) ∧
      (StoredNeeded.emit input resources.words).size = input.size ∧
      (∀ s ∈ source.protected, s.bytes (StoredNeeded.emit input resources.words) = s.bytes input) ∧
      (∀ s bytes, (s,bytes) ∈ resources.words → s.bytes (StoredNeeded.emit input resources.words) = bytes) := by
  refine ⟨?_,StoredNeeded.emit_size,?_,?_⟩
  · simp [RemovalSource.compact,resources.assigned,DynamicRows.write_useful resources.licensed,
      Bind.bind,Except.bind]
  · exact fun _ member => StoredNeeded.emit_read resources.licensed member
  · exact fun _ _ member => StoredNeeded.emit_word resources.licensed member

/-- Remove each elected table's path rows without merging distinct nonpath rows. -/
def removePaths (input : ByteArray) : Except String ByteArray := do
  let source ← removalSource input
  let v := source.view
  if source.tables.all (fun t => t.rows.all DynamicRows.retained) then return input
  let out ← source.compact input
  let target ← view out
  need ((← target.dynamicStrings out) == ((← v.dynamicStrings input).filter (fun r => r.1 != 15 && r.1 != 29)))
    "linked path removal readback differs"
  if let some layers := target.i386Pages out then
    need ((← target.i386ProgramOrigins out layers) == (source.runtime.map Prod.fst).toList)
      "path removal changes runtime program origins"
    for (origin,expected) in source.runtime do
      let (rows,_,pool) ← target.mappedStringTable out layers origin
      need ((← refStrings pool rows) == expected) "runtime path removal readback differs"
  else
    need ((← runtimeStrings target out) == ((← v.dynamicStrings input).filter (fun r => r.1 != 15 && r.1 != 29)))
      "runtime path removal readback differs"
  retainRuntimeRelocations input out
  return out

theorem removePaths_absent (sourceRead : removalSource input = .ok source)
    (absent : source.tables.all (fun t => t.rows.all DynamicRows.retained) = true) :
    removePaths input = .ok input := by
  simp [removePaths,sourceRead,absent,Bind.bind,Except.bind,pure,Except.pure]

/-- Ordered dynamic string observations after removing the selected names and path tags. -/
def keptDynamicStrings (names : List ByteArray) (paths : Bool) (refs : Array (Nat × ByteArray)) :=
  refs.filter fun (tag,text) => !(tag == 1 && names.contains text || paths && (tag == 15 || tag == 29))

/-- Interpret each row against the consuming role's original string pool. -/
def neededAssignments (input : ByteArray) (f : Format) (role : DynamicStringRole)
    (names : List ByteArray) (paths : Bool) : Except String StoredNeeded.Words := do
  let table : StringTable := ⟨role.pool.bytes input⟩
  DynamicRows.assignments input f ⟨role.table,role.rows⟩ fun (tag,value) => do
    if tag == 1 then
      let some name := table.lookup value | throw "invalid NEEDED name"
      return !names.contains name
    return !(paths && (tag == 15 || tag == 29))

structure NeededRemovalPlan (input : ByteArray) where
  source : View
  selected : view input = .ok source
  before : Array (Nat × ByteArray)
  words : StoredNeeded.Words

/-- The shared row constructor computes only original-source assignments. -/
def planNeededRemoval (input : ByteArray) (names : List ByteArray) (paths : Bool) :
    Except String (NeededRemovalPlan input) := do
  let ⟨v,selected⟩ ← StoredNeeded.marked (view input)
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  let refs ← v.dynamicStrings input
  need ((← runtimeStrings v input) == refs) "source runtime string meanings differ"
  let rows ← v.format.rows input dyn.file
  let words ← neededAssignments input v.format ⟨dyn.file,rows,pool.file⟩ names paths
  return ⟨v,selected,refs,words⟩

/-- Stable compaction uses the same source-copy rows and residual NULL as path removal. -/
def removeDynamicStringsBytes (input : ByteArray) (libs : List ByteArray) (paths : Bool := false) :
    Except String ByteArray := do
  if !paths && libs.isEmpty then return input
  if paths && libs.isEmpty then return ← removePaths input
  let plan ← planNeededRemoval input libs paths
  let expected := keptDynamicStrings libs paths plan.before
  if expected == plan.before then return input
  let out := StoredNeeded.emit input plan.words
  let target ← view out
  need ((← target.dynamicStrings out) == expected && (← runtimeStrings target out) == expected)
    "NEEDED removal readback differs"
  return out

def removeDynamicStrings (input : ByteArray) (libs : List String) (paths : Bool := false) : Except String ByteArray :=
  removeDynamicStringsBytes input (libs.map String.toUTF8) paths

/-- Counted requests are normalized before their first-NUL ELF observations. -/
def addedDynamicStrings (names : List ByteArray) (refs : Array (Nat × ByteArray)) :=
  (nameSet names).toArray.map (fun name =>
    (1,(StringTable.findNullFrom name 0 0).getD name)) ++ refs

/-- Match the existing command semantics: sorted distinct additions precede
    the retained dependency sequence, including its original duplicates. -/
def addDynamicNeededBytes (input : ByteArray) (libs : List ByteArray) (page : Nat)
    (keepOld : Bool) : Except String ByteArray := do
  let names := (nameSet libs).reverse
  let first :: rest := names | return input
  let stored : Except String ByteArray := do
    let mut out := input
    for lib in names do
      need ((StringTable.findNullFrom lib 0 0).isNone) "counted NEEDED body requires storage"
      let v ← view out
      out ← storedStringRow v out lib 1 true
    return out
  let out ← match stored with
    | .ok out => pure out
    | .error _ => do
      let payload := if rest.isEmpty then first else
        rest.foldl (fun bytes name => bytes ++ name.push 0) (first.push 0)
      let out ← insertDynamicString input payload 1 true none page keepOld
      let mut out := out
      for lib in rest do
        let v ← view out
        match storedStringRow v out ((StringTable.findNullFrom lib 0 0).getD lib) 1 true with
        | .ok next => out := next
        | .error _ => out ← insertDynamicString out lib 1 true none page keepOld
      return out
  let target ← view out
  let before ← (← view input).stringRoles input
  need ((← target.stringRoles out) == before.map (addedDynamicStrings libs)) "NEEDED additions readback differs"
  return out
def addDynamicNeeded (input : ByteArray) (libs : List String) (page : Nat) (keepOld : Bool) : Except String ByteArray :=
  addDynamicNeededBytes input (libs.map String.toUTF8) page keepOld
end Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView
/-- Actual public helper identity on independently decoded pathless sources. -/
theorem removeDynamicStrings_absent (sourceRead : removalSource input = .ok source)
    (absent : source.tables.all (fun t => t.rows.all DynamicRows.retained) = true) :
    removeDynamicStrings input [] true = .ok input := by
  simp [removeDynamicStrings,removeDynamicStringsBytes,removePaths_absent sourceRead absent,Bind.bind,Except.bind,pure,Except.pure]
end Patchelf.Elf.ClassView
