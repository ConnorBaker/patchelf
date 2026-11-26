import DedicatedResources

namespace DedicatedRealization
open Editor Editor.Header Editor.ResolutionNote ElfTheory DedicatedSource OccurrenceErase ResidualFile
open private fromE start acquire acquireWith from DedicatedResources
open private unreferenced from Editor.ResolutionErase
open private zero_size from DedicatedDirectory

inductive Retirement where
  | named | elected
  deriving DecidableEq

/-- Raw bytes are enrolled either at the named section alone, or also at the
    original nominal program position and every present original page binding. -/
def backings (policy : Retirement) (src : ByteArray) (s : Entry) (t : OriginalTable src true) :=
  s.file :: match policy with
  | .named => []
  | .elected => t.selected.file :: (DedicatedCarriers.roots src.size t.rows t.selected).reduceOption

structure Result (src : ByteArray) (extra : List Area) (policy := Retirement.named) where
  meaning : Meaning
  plan : Plan
  read : interpret src = some meaning
  sufficient : plan.capacity src (residual meaning)
  enrolled : ∀ a ∈ extra, a ∈ plan.held
  sectionRow : Entry
  named : (Section.namedEntry src sectionName).toOption = some sectionRow
  program : OriginalTable src true
  consumed : electedProgram program.rows meaning = some program.selected
  retirement : ∀ a ∈ backings policy src sectionRow program,
    (a.pos,DedicatedDirectory.blankBytes a.len) ∈ plan.writes

def Result.out (r : Result src extra policy) := emit src r.plan.writes

theorem Result.fresh (r : Result src extra policy) : state r.out = residual r.meaning :=
  (r.plan.from_capacity r.sufficient).2.1

theorem Result.notes (r : Result src extra policy) : remaining src = some (state r.out) := by
  simp [remaining,r.read,r.fresh]

theorem Result.size (r : Result src extra policy) : r.out.size = src.size :=
  (r.plan.from_room r.sufficient.1).1

theorem Result.kept (r : Result src extra policy) (mem : a ∈ r.plan.held) :
    a.bytes r.out = a.bytes src := (r.plan.from_room r.sufficient.1).2.2 a mem

theorem Result.extra_kept (r : Result src extra policy) (mem : a ∈ extra) :
    a.bytes r.out = a.bytes src := r.kept (r.enrolled a mem)

theorem Result.clears (r : Result src extra policy) (h : a ∈ backings policy src r.sectionRow r.program) :
    a.bytes r.out = DedicatedDirectory.blankBytes a.len := by
  have w := (r.plan.from_room r.sufficient.1).2.1 _ (r.retirement a h)
  simpa only [site,zero_size,Area.bytes,Area.stop,Result.out] using w

theorem Result.zeroed (r : Result src extra policy) :
    r.sectionRow.file.bytes r.out = DedicatedDirectory.blankBytes r.sectionRow.file.len :=
  r.clears (.head _)

/-- Original section, program, mapping and dynamic roots needed by the licensing
    readers. The selected section ordinal must be unreferenced. -/
structure Source (src : ByteArray) where
  meaning : Meaning
  read : interpret src = some meaning
  s : OriginalTable src false
  t : OriginalTable src true
  tChosen : electedProgram t.rows meaning = some t.selected
  labels : Entry
  ls : Section.stringTable (start src) s.rows = .ok labels
  old : Removal.Original src
  elected : acquire src meaning false = some s ∧ acquire src meaning true = some t ∧ Removal.original? src = some old

def source? (src : ByteArray) : Option (Source src) := do
  let ⟨m,read⟩ ← (interpret src).attach
  let ⟨s,hs⟩ ← (acquire src m false).attach
  let ⟨⟨t,chosen⟩,ht⟩ ← (acquireWith src m true).attach
  let ⟨labels,ls⟩ ← fromE (Section.stringTable (start src) s.rows)
  guard (← (unreferenced (format src) src s.rows s.ordinal).toOption)
  let ⟨old,ho⟩ ← (Removal.original? src).attach
  have h : acquireWith src m true = some ⟨t,chosen⟩ := ht
  return ⟨m,read,s,t,chosen rfl,labels,ls,old,hs,by simp [acquire,h],ho⟩

def Source.writes (o : Source src) (policy : Retirement) : Writes :=
  let zero := (backings policy src o.s.selected o.t).map fun a => (a.pos,DedicatedDirectory.blankBytes a.len)
  o.t.assignment :: o.s.assignment :: zero.eraseDups

def Source.storage? (o : Source src) (policy : Retirement) :=
  ResidualFile.storage? o.old o.s.rows o.t.rows o.s.base (o.writes policy)

def Source.plan (o : Source src) (extra : List Area) (policy : Retirement) (external : List Area) : Plan :=
  let kept := DedicatedCarriers.held src.size o.t.rows [] (DedicatedCarriers.survivors o.t.rows 4 o.t.base)
  ⟨o.writes policy,⟨0,64⟩ :: extra ++ external ++ kept⟩

abbrev Source.available (o : Source src) (extra : List Area) (policy : Retirement) (external : List Area) :=
  let p := o.plan extra policy external
  p.room src ∧ OriginalInputs src p o.meaning o.s o.t o.labels

def Source.result (o : Source src) (ok : o.available extra policy external) : Result src extra policy :=
  ⟨o.meaning,o.plan extra policy external,o.read,from_original ok.1 o.s o.t
    (by simp [OriginalTable.scheduled,Source.plan,Source.writes])
    (by simp [OriginalTable.scheduled,Source.plan,Source.writes]) o.ls ok.2,
    fun _ mem => .tail _ (List.mem_append_left _ (List.mem_append_left _ mem)),o.s.selected,o.s.named rfl,
    o.t,o.tChosen,fun a mem => .tail _ (.tail _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,mem,rfl⟩)))⟩

def derive? (src : ByteArray) (extra : List Area := []) (policy := Retirement.named) : Option (Result src extra policy) := do
  let o ← source? src
  let external ← o.storage? policy
  if h : o.available extra policy external then return o.result h else none

/-- The ordinary research entry selects the computed assignments when original
    subscribers and byte permissions admit them. No prospective note or file
    is an input to the implication. -/
theorem from_source (source : source? src = some o) (storage : o.storage? policy = some external)
    (available : o.available extra policy external) :
    derive? src extra policy = some (o.result available) := by
  simp [derive?,source,storage]
  exact available

end DedicatedRealization
