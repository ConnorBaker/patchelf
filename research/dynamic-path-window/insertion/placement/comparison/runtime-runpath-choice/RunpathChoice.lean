import PoolSlotEffect
import SingleSourceNewText

namespace ElfDenotation.RunpathChoice
open Growth LocalRoles RoleCore DirectSpecification NameOnly.RuntimeCore

/-- Follow the runtime DYNAMIC string roles through their own selected pool.
Return every mode and text in occurrence order, independently of addresses and indices. -/
def references (file : Buffer) := (runtimeEntries file).map fun entries =>
  entries.filterMap fun e => e.text.map (e.tag, ·)

def Stored (src : Buffer) (text : Text) : Prop :=
  ∃ before next got, ∃ i : Fin (256^8), DirectBoundary.readBoundary src = .ok before ∧
    PoolSlot.Room before next got ∧
    readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size i.val = .ok text

def Useful (src : Buffer) (text : Text) := Stored src text ∨ SingleSourceNewText.Admitted src text

def isPath (ref : Nat × Text) := ref.1 == 15 || ref.1 == 29

/-- The two ordered lists forget the interleaving of paths and other string references. -/
def observe (file : Buffer) := (references file).map fun refs =>
  (refs.filter isPath, refs.filter (fun r => !isPath r))

def Effect (src dst : Buffer) (text : Text) : Prop :=
  ∃ retained, observe src = .ok ([],retained) ∧ observe dst = .ok ([(29,text)],retained)

inductive Policy where | stored | fresh deriving Repr
structure Result (src : Buffer) (text : Text) where
  target : Buffer
  policy : Policy
  useful : Useful src text
  effect : Effect src target text

private theorem observed (oldRead : runtimeEntries src = .ok old)
    (absent : ∀ e ∈ old, e.tag ≠ 15 ∧ e.tag ≠ 29)
    (newRead : runtimeEntries dst = .ok (old ++ [PathOrderProjection.pathEntry .runpath text])) :
    Effect src dst text := by
  let refs := old.filterMap fun e => e.text.map (e.tag, ·)
  have before : references src = .ok refs := by rw [references,oldRead]; rfl
  have after : references dst = .ok (refs ++ [(29,text)]) := by
    simp [references,newRead,Except.map,List.filterMap_append,PathOrderProjection.pathEntry,
      RequestedEffects.PathMode.tag,refs]
  have none : refs.filter isPath = [] := List.filter_eq_nil_iff.mpr (by
    intro ref mem
    obtain ⟨e,he,h⟩ := List.mem_filterMap.mp mem
    cases htext : e.text <;> simp [htext] at h
    subst ref
    simp [isPath,(absent e he).1,(absent e he).2])
  exact ⟨refs.filter (fun r => !isPath r),by rw [observe,before]; simp [Except.map,none],
    by rw [observe,after]; simp [Except.map,List.filter_append,none,isPath]⟩

private theorem absent_of_rows {payload : SharedDynamicFormat.Payload}
    (rows : payload.rows = payload.entries.map Entry.row)
    (absent : ∀ r ∈ payload.rows, r.1.val ≠ 15 ∧ r.1.val ≠ 29) :
    ∀ e ∈ payload.entries.map entryMeaning, e.tag ≠ 15 ∧ e.tag ≠ 29 := by
  intro e mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact absent x.row (rows.symm ▸ List.mem_map_of_mem hx)

private def storedResult (x : {dst : Buffer // ∃ p, PoolSlot.prepare src text=.ok p ∧
    PoolSlot.run src .runpath text=.ok dst ∧ PoolSlot.Effect p .runpath dst}) : Result src text :=
  ⟨x.val,.stored,by
    obtain ⟨p,_,_,_⟩ := x.property
    exact Or.inl ⟨p.before,p.slots.next,p.slots.got,p.code.index,p.source,p.slots.room,p.code.denotes⟩,
    by
      obtain ⟨p,_,_,eff⟩ := x.property
      exact observed (runtimeEntries_source p.before)
        (absent_of_rows (entries_sound (NeededSourceFacts.source_entries p.before)).1 p.slots.room.pathless)
        eff.runtime⟩

private theorem read_runtime (h : RuntimeTrailingRemoval.runtime file = .ok payload) :
    runtimeEntries file = .ok (payload.entries.map entryMeaning) := by
  unfold RuntimeTrailingRemoval.runtime at h
  cases hd : runtimeHeader file with
  | error => simp [hd,Bind.bind,Except.bind] at h
  | ok pair =>
    obtain ⟨o,eh⟩ := pair
    cases ps : readPrograms file o eh with
    | error => simp [hd,ps,Bind.bind,Except.bind] at h
    | ok programs =>
      apply runtimeEntries_of_reads hd ps
      rw [show SharedDocument.dynamicOwners = RuntimeTrailingRemoval.owners by rfl]
      simpa only [hd,ps,Bind.bind,Except.bind] using h

private def freshResult (x : SingleSourceNewText.Result src text) : Result src text :=
  ⟨x.target,.fresh,Or.inr x.admitted,by
    obtain ⟨o,eh,ps,p,owner,last,hd,pr,de,_,g⟩ := x.admitted
    have same : p = x.old := by
      simpa [RuntimeTrailingRemoval.runtime,hd,pr,de,Bind.bind,Except.bind] using x.before
    subst p
    have abs := absent_of_rows (entries_sound (SharedDynamicFormat.decode_sound _ de).2.2).1
      (fun r hr => by simpa [RuntimeTrailingRemoval.retained] using List.all_eq_true.mp g.pathless r hr)
    apply observed (read_runtime x.before) abs
    simpa [List.map_append,entryMeaning,PathOrderProjection.pathEntry,RuntimeSlot.pathRow,
      RequestedEffects.PathMode.tag] using read_runtime x.after⟩

/-- Prefer a stored suffix; use the vacant tail if that policy cannot realize the request. -/
def set (src : Buffer) (text : Text) : Except String (Result src text) :=
  match PoolSlot.certified src .runpath text with
  | .ok x => .ok (storedResult x)
  | .error _ => (SingleSourceNewText.run src text).map freshResult

theorem accepts_iff : (set src text).isOk ↔ Useful src text := by
  constructor
  · intro good
    cases run : set src text with
    | ok x => exact x.useful
    | error => rw [run] at good; cases good
  · intro useful
    cases hit : PoolSlot.certified src .runpath text with
    | ok => rw [set,hit]; rfl
    | error =>
      rcases useful with ⟨b,n,g,i,h,r,t⟩ | fresh
      · obtain ⟨_,ok⟩ := PoolSlot.certified_useful h r i t .runpath
        simp [hit] at ok
      · have ok := SingleSourceNewText.accepts_iff.mpr fresh
        cases run : SingleSourceNewText.run src text with
        | error => rw [run] at ok; cases ok
        | ok => rw [set,hit,run]; rfl

end ElfDenotation.RunpathChoice
