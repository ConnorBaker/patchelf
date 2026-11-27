import OccurrenceErase
import ResidualPlan
import CarrierHeader

namespace ResidualFile
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition
open private unreferenced from Editor.ResolutionErase

open DedicatedDirectory (blankBytes)

namespace Carrier
open OccurrenceErase

/-- A leading frame exposes its tail by advancing one PHDR and all its views. -/
def shift (r : Record) := r.frame.elim 0 fun a => if a.pos = 0 then a.len else 0

def window (a : Area) (delta width : Nat) : Area := ⟨a.pos+delta,width⟩

/-- Classify each requested region as original bytes to retain or bytes to
    install. Identical writes to a shared backing need one assignment. -/
def supply (src : ByteArray) (qs : List (Area × ByteArray)) : Option Plan :=
  if qs.all (fun q => q.1.len == q.2.size && q.1.stop ≤ src.size) then
    let parts := qs.partition fun q => q.1.bytes src == q.2
    some ⟨(parts.2.map fun q => (q.1.pos,q.2)).eraseDups,parts.1.map Prod.fst⟩
  else none

theorem supply_iff : (supply src qs).isSome ↔
    ∀ q ∈ qs, q.1.len = q.2.size ∧ q.1.stop ≤ src.size := by
  unfold supply
  split <;> simp_all [List.all_eq_true] <;> assumption

theorem supply_claim {src qs plan a b} (bound : supply src qs = some plan) (mem : (a,b) ∈ qs) :
    (a ∈ plan.held ∧ a.bytes src = b) ∨ ((a.pos,b) ∈ plan.writes ∧ a.len = b.size) := by
  have sized := (supply_iff.mp (Option.isSome_iff_exists.mpr ⟨_,bound⟩)) _ mem
  unfold supply at bound
  split at bound <;> simp only [Option.some.injEq,reduceCtorEq] at bound
  · subst plan
    by_cases same : a.bytes src = b
    · left
      exact ⟨by simp only [List.partition_eq_filter_filter,List.mem_map,List.mem_filter]
                exact ⟨(a,b),⟨mem,by simpa using same⟩,rfl⟩,same⟩
    · right
      refine ⟨?_,sized.1⟩
      simp only [List.partition_eq_filter_filter,List.mem_eraseDups,List.mem_map,List.mem_filter]
      exact ⟨(a,b),⟨mem,by simpa using same⟩,rfl⟩

def fit (src : ByteArray) (delta width : Nat) (bs : List (Area × Record)) : Option Plan :=
  if bs.all (fun b => delta+width ≤ b.1.len) then
    supply src (bs.map fun b => (window b.1 delta width,b.2.foreign))
  else none

theorem fit_iff : (fit src delta width bs).isSome ↔
    ∀ b ∈ bs, delta+width ≤ b.1.len ∧ width = b.2.width ∧ (window b.1 delta width).stop ≤ src.size := by
  unfold fit
  split
  · rename_i room
    simp only [supply_iff,List.forall_mem_map,Record.size_foreign]
    simp only [List.all_eq_true,decide_eq_true_eq] at room
    exact ⟨fun h b m => ⟨room b m,h b m⟩,fun h b m => (h b m).2⟩
  · rename_i lack
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    exact fun h => lack (List.all_eq_true.mpr fun b m => decide_eq_true (h b m).1)

theorem claim {src delta width bs plan a r} (bound : fit src delta width bs = some plan)
    (mem : (a,r) ∈ bs) :
    (window a delta width ∈ plan.held ∧ (window a delta width).bytes src = r.foreign) ∨
      ((a.pos+delta,r.foreign) ∈ plan.writes ∧ width = r.foreign.size) := by
  unfold fit at bound
  split at bound <;> try contradiction
  exact supply_claim bound (List.mem_map.mpr ⟨(a,r),mem,rfl⟩)

end Carrier

/-- Keep original section ordinals and LOADs. The chosen runtime occurrence can
    have a distinct file origin from the named packet. The old named packet
    can be cleared. A subscriber requiring its former bytes can veto that request. -/
def bindObserved? (src : ByteArray) (b : OccurrenceErase.Bindings) (extra : List Area := [])
    (clearNamed := true) : Option Plan := do
  let o ← Removal.original? src
  let f := format src
  let (pt,ps) := b.programTable
  let (st,ss) := b.sectionTable
  let s := b.named
  let [(_,named)] := b.sections.filter (·.2.frame.isSome) | none
  guard (named.consumed && (← (unreferenced f src ss ((s.base-st.pos)/f.stride false)).toOption))
  let mut program : Writes := []
  let mut data : Writes := []
  let mut kept : List Area := []
  for (p,record,worlds) in b.programs do
    let pages := worlds.map (Option.map Prod.snd)
    let newSize ← OccurrenceErase.programWidth p.file.len record pages
    let mapped := worlds.reduceOption
    if record.frame.isNone && pages.all (·.all (·.frame.isNone)) then
      kept := p.file :: mapped.map Prod.fst ++ kept
      continue
    let base := p.base-pt.pos
    if OccurrenceErase.omitCarrier record pages then
      program := (base,blankBytes (f.stride true)) :: program
    else
      let delta := Carrier.shift record
      let payload ← Carrier.fit src delta newSize ((p.file,record) :: mapped)
      kept := payload.held ++ kept
      data := payload.writes ++ data
      let row ← DedicatedDirectory.header? src p delta newSize
      program := (base,row) :: program
  let directory := emit (st.bytes src) [(s.base-st.pos,blankBytes (f.stride false))]
  let retired := if clearNamed then [(s.file.pos,blankBytes s.file.len)] else []
  let writes := [(pt.pos,emit (pt.bytes src) program),(st.pos,directory)] ++ retired ++ data.eraseDups
  let protectedAreas ← storage? o ss ps s.base writes
  let retainedNamed := if clearNamed then [] else [s.file]
  return ⟨writes,⟨0,64⟩ :: retainedNamed ++ extra ++ protectedAreas ++ kept⟩

/-- Expose the plan conditional on the supplied meaning being the original projection. -/
def bind? (src : ByteArray) (meaning : OccurrenceErase.Meaning) (extra : List Area := [])
    (clearNamed := true) : Option Plan := do
  let b ← OccurrenceErase.observe? src
  guard (b.meaning == meaning)
  bindObserved? src b extra clearNamed

def erase? (src : ByteArray) (extra : List Area := []) (clearNamed := true) := do
  let b ← OccurrenceErase.observe? src
  let plan ← bindObserved? src b extra clearNamed
  plan.realize src (OccurrenceErase.residual b.meaning)

/-- The target and region bindings are elected on the input. Whether the
    named and mapped readers can be satisfied uses only the planned directories,
    prescribed payloads, and finite retained input regions. -/
theorem from_source (read : OccurrenceErase.interpret src = some m) (bound : bind? src m extra clearNamed = some p)
    (available : p.capacity src (OccurrenceErase.residual m)) : let out := emit src p.writes; erase? src extra clearNamed = some out ∧
      state out = OccurrenceErase.residual m ∧ out.size = src.size ∧
      (∀ w ∈ p.writes, (site w).bytes out = w.2) ∧ ∀ a ∈ p.held, a.bytes out = a.bytes src := by
  cases original : OccurrenceErase.observe? src with
  | none => simp [OccurrenceErase.interpret,original] at read
  | some b =>
    obtain rfl : b.meaning = m := by simpa [OccurrenceErase.interpret,original] using read
    cases same : b.meaning == b.meaning <;> simp [bind?,original,same,guard,failure] at bound
    simpa [erase?,original,bound] using p.from_capacity available

end ResidualFile
