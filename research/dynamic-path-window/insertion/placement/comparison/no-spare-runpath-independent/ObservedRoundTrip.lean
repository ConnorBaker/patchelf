import RehomeChoice
namespace ElfDenotation.RehomeChoice.Review
open Growth LocalRoles DirectBoundary

private theorem names_from_boundary (doc : Boundary file) :
    RuntimeSymbolSelection.observeNames file = (SelectedSymbols.observe file).map (List.map Prod.fst) := by
  rw [RehomeReferences.compact_read doc,RehomeReferences.symbols_read doc,doc.hashSymbols]
  simp [Except.map,List.map_map,Function.comp_def,SelectedSymbols.meaning]

/-- Interpret the actual final bytes of the two checked steps. The original
    watch is carried through both steps; successful removal in general is a
    separate source-applicability question. -/
theorem roundtrip_common (run : TypedGapInsertion.roundTrip src mode text = .ok result) :
    SymbolRunpathChoice.observe result.val = SymbolRunpathChoice.observe src := by
  have paths := RehomeReferences.roundtrip_observed run
  obtain ⟨b,_,mid,a,_,_,_,_,_,inserted,removed,_⟩ := result.property
  obtain ⟨n,start,middle⟩ := RehomeReferences.selected_names inserted
  obtain ⟨_,middle',finish⟩ := RehomeReferences.selected_names removed
  have names := (names_from_boundary a).trans (finish.trans (middle'.symm.trans (middle.trans
    (start.symm.trans (names_from_boundary b).symm))))
  simp only [SymbolRunpathChoice.observe,paths,names]

end ElfDenotation.RehomeChoice.Review
