import ObjectElection
import ObjectSpelling
import MappedElection
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded MappedRequirements

/-- Standalone projection of the actual i386 requirement reader's object data. -/
def observedObjects (bs : ByteArray) : Except String (Option (List ObjectValue)) := do
  let v ← view bs
  let some layers := v.i386Pages bs | return none
  return some (← objectValues v bs layers (← objectLocations v bs))

theorem observed_of_elect (h : elect src = .ok (some role)) :
    observedObjects src = .ok (some role.objectData) := by
  obtain ⟨v,ls,objs,data⟩ := elected_source h
  simp [observedObjects,v,ls,objs,data,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- The emitted image is reopened at its own header, SHT, and LOADs.
    Every applicability premise is a read or finite byte equation on src. -/
theorem observedObjects_spelling (old text : ByteArray) (role : Source)
    (source : elect src = .ok (some role)) (id : identify src = .ok role.view.format)
    (materials : spellingMaterials src old text role = .ok (ws,reads))
    (licensed : Licensed src ws reads) (covered : spellingObjectsCovered src role ws = true)
    (roots : Licensed src ws (MappedElection.support src role.view))
    (tables : ∀ t ∈ role.view.sections.zipIdx.toList, SymbolCellsCovered role.view src ws t) :
    ∃ out, (do let (w,r) ← spellingMaterials src old text role; spellBytes src w r) = .ok out ∧
      (∀ w ∈ ws, w.1.bytes out = w.2) ∧ observedObjects out = .ok (some role.objectData) := by
  obtain ⟨v,ls,objs,_⟩ := elected_source source
  obtain ⟨newV,newLs,_⟩ := MappedElection.selectors src ws role.view id v roots
  have newObjects := (objectLocations_emitted role.view src ws tables).trans objs
  obtain ⟨out,ran,wrote,data⟩ := spelling_objects_useful old text role source materials licensed covered
  have eq : out = emit src ws := by
    have h := (spellBytes_useful licensed).1
    simpa [materials,h,Bind.bind,Except.bind] using ran.symm
  subst out
  refine ⟨_,ran,wrote,?_⟩
  simp [observedObjects,newV,newLs,ls,newObjects,data,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.observedObjects_spelling
