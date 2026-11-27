import ElfTheory.FirstPath

namespace ElfTheory
open Editor.Header

theorem path_from_relocation (o : Removal.Original src)
    (gate : Addition.changesPath? src name force = some true)
    (capacity : Addition.Source src [name] (Addition.pathSelection force))
    (held : RelocationTargets.protect? src o.root.f o.root.machine o.root.programs o.rows o.root.runtime = some areas) :
    ∃ out, FirstPath.set? src name force = some out ∧ Addition.PathReads src out name force ∧
      ∀ a ∈ areas, a.bytes out = a.bytes src := by
  obtain ⟨out,chosen,path⟩ := Addition.path_from_source gate capacity
  refine ⟨out, FirstPath.prior chosen, path, ?_⟩
  obtain ⟨initial,final,original,ws,d,spans,_,_,_,_,_,_,_,_,_,enrolled,keeps⟩ := path
  have eq := Option.some.inj (o.selected.symm.trans initial.selected)
  subst initial
  simp [Addition.enrolled?, Removal.subscribers?, held, Option.bind_eq_some_iff] at enrolled
  obtain ⟨_,⟨objects,_,rfl⟩,_⟩ := enrolled
  exact fun a ha => keeps a (List.mem_append_left _ ha)
end ElfTheory
