import ElfTheory.FirstPath

namespace ElfTheory.Addition
open Editor Editor.Header Acquisition

def OriginalObjects (src out : ByteArray) : Prop :=
    ∃ (o : Removal.Original src) (targets : List Area) (objects : List PoolUses.Object),
      (PoolUses.objectsFor targets src.size o.root.programs o.root.sections o.root.f o.rows).run.run src = .ok objects ∧
      ∀ mem chunks, (mem,chunks) ∈ objects → ∀ a b, (a,b) ∈ chunks → a.bytes out = a.bytes src

/-- Every original object chunk, including an original relocation's enrolled
    VERSYM pair, retains its bytes in the selected path result. -/
theorem SlotReads.original_objects (h : SlotReads src out name force true) : OriginalObjects src out := by
  have notes := h.notes
  obtain ⟨o,_,_,ws,d,sp,_,_,_,_,_,_,_,_,rfl,read,kept⟩ := h
  let targets := (ws.map fun (w : Nat × ByteArray) => Area.mk w.1 w.2.size) ++ (if d then [o.root.named.file] else [])
  have same : ResolutionNote.state (View.schedule src ws) = ResolutionNote.state src := by simpa only [View.schedule_eq] using notes
  simp [enrolled?,same,guard,bind,Option.bind_eq_some_iff] at read
  have sub : Removal.subscribers? src o.root o.rows targets = some sp := read.1
  simp [Removal.subscribers?,bind,Option.bind_eq_some_iff] at sub
  obtain ⟨objects,found,relo,_,rfl⟩ := sub
  refine ⟨o,targets,objects,?_,?_⟩
  · cases he : (PoolUses.objectsFor targets src.size o.root.programs o.root.sections o.root.f o.rows).run.run src <;>
      simp_all [Except.toOption]
  · intro mem chunks own a b hit
    exact kept a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(mem,chunks),own,List.mem_map.mpr ⟨(a,b),hit,rfl⟩⟩))
theorem path_objects_from_source (changed : changesPath? src name force = some true)
    (resource : Source src [name] (pathSelection force)) :
    ∃ out, setPath? src name force = some out ∧ OriginalObjects src out := by
  obtain ⟨out,chosen,reads⟩ := path_from_source changed resource
  exact ⟨out,chosen,reads.1.original_objects⟩

end ElfTheory.Addition

namespace ElfTheory.PoolUses
open Editor.Header Acquisition

private theorem gathered (xs : List Area) (acc : List (Area × ByteArray)) (v : View) :
    ((List.mapM.loop (m := Reading) (fun a => return (a,← fetch a)) xs acc).run.run v) =
      .ok (acc.reverse ++ xs.map fun a => (a,v.area a)) := by
  induction xs generalizing acc with
  | nil => simp [List.mapM.loop]; rfl
  | cons a xs ih =>
    simp only [List.mapM.loop,reading_bind,List.map_cons]
    change (List.mapM.loop (m := Reading) (fun a => return (a,← fetch a)) xs ((a,v.area a)::acc)).run.run v = _
    simpa using ih ((a,v.area a)::acc)
theorem versionWord_from {src : ByteArray} (width : base+2*i+2 ≤ f.limit)
    (source : LoadMapping.originalAreas? src.size ps pages [⟨base+2*i,2⟩] = some (a::as)) :
    (versionWord f src.size ps pages base i).run.run src =
      .ok (⟨base+2*i,2⟩,(a::as).map fun s => (s,s.bytes src)) := by
  simp [versionWord,Area.stop,width,source,reading_bind,List.mapM,gathered]
  rfl

end ElfTheory.PoolUses

namespace ElfTheory.FirstPath

theorem alternate_selected (noResident : Addition.setPath? src name force = none)
    (noFirst : (if force then none else (choose? src name).map Plan.output) = none)
    (published : set? src name force = some out) : VersionResult src out := by
  have last : (alternatePath? src name force).map Subtype.val = some out := by
    simpa [set?,noResident,noFirst] using published
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp last
  exact p.property

end ElfTheory.FirstPath
