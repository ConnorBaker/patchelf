import RuntimeSymbolSelection
import RehomeElectionFacts
import RehomeSymbolNames

namespace ElfDenotation.RehomeReferences
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SectionVersions NameOnly.RuntimeCore
open UsefulConstruction DirectBoundary SharedDocument TypedGapInsertion GapInsertion

/-- Both selectors start from the bytes. Their common Boundary already certifies every election
    and bounded read required by the lighter observer. The converse is unnecessary. -/
theorem compact_read (b : Boundary src) :
    RuntimeSymbolSelection.observeNames src = .ok (b.symbolCells.map SymbolObservation.Cell.semanticName) := by
  obtain ⟨address,i,linked,e,tag,stride,chosen,link,width,mapped,origin,coordinates⟩ :=
    symbol_selection_source b.symbolsRead
  obtain ⟨get,kind,pa,po,pn⟩ := linked_facts link
  obtain ⟨ptr,len,pool,poolMap,poolOff⟩ := pool_reads b
  have used := List.mem_filter.mp (chosen ▸ List.mem_singleton_self i)
  simp only [Bool.and_eq_true,beq_iff_eq] at used width
  let row := b.image.sections.rows[i]
  change ((field row .entrySize = 24 ∧ field row .fileSize % 24 = 0) ∧ _) at width
  have nonzero : 0 < field row .fileSize := of_decide_eq_true width.2
  have ea : field row .address = address := used.2.2
  have mult : field row .fileSize / 24 * 24 = field row .fileSize := by
    have := width.1.2
    omega
  let rt : RuntimeSymbolBindings.Input := ⟨b.image.order,b.image.header,b.image.programs,b.image.layout.program,b.image.dynamic.rows⟩
  let l : SectionSymbolNames.Layout := ⟨b.image.order,i.val,field row .link,field row .offset,
      field row .fileSize/24,field linked.row .offset,field linked.row .fileSize,
      field row .address,field linked.row .address⟩
  have sectRows := SectionSymbolNames.fromRows_of_selected (order := b.image.order) i chosen
    (by simp only [Bool.and_eq_true,beq_iff_eq]; exact width.1) get (beq_iff_eq.mpr kind)
  obtain ⟨tbl,_,same⟩ := SharedSectionFormat.decodeOwnedWith_rows (source_row_stages b).2.2
  have sections := same.symm ▸ tbl.rowsObserved
  have elected : SectionSymbolNames.selectAt src address = .ok l := by
    change SectionSymbolNames.fromRows b.image.order address b.image.sections.rows = .ok l at sectRows
    simp only [SectionSymbolNames.selectAt,(source_row_stages b).1,sections,Bind.bind,Except.bind,sectRows]
  have runtime : RuntimeSymbolBindings.readInput src = .ok rt := RuntimeSymbolBindings.of_reads
    (source_row_stages b).1 b.programsRead b.image.layout.programSelected (source_row_stages b).2.1
  have addr : RuntimeSymbolSelection.address rt = .ok address := by
    simp [RuntimeSymbolSelection.address,rt,tag,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have pos : 0 < field row .fileSize/24 := by omega
  have symMap := RuntimeSymbolSelection.mappedAt_iff.mpr ⟨e,mapped,origin⟩
  change RuntimeSymbolSelection.mappedAt src.size b.image.programs address (field row .fileSize) (field row .offset) = .ok () at symMap
  have strMap := RuntimeSymbolSelection.mappedAt_iff.mpr ⟨pool,poolMap,poolOff⟩
  have pfit := pool.fits
  rw [poolOff,(mapExtent_fields poolMap).2] at pfit
  have checked : RuntimeSymbolSelection.check src.size rt l = .ok () := by
    simp [RuntimeSymbolSelection.check,rt,l,pa,pn,po,ea,mult,pos,stride,ptr,len,pfit,symMap,strMap,
      require,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have selected := RuntimeSymbolSelection.select_of_reads runtime addr elected checked
  have offset := congrArg (fun t : Nat × Nat × Nat × Nat => t.2.2.1) coordinates
  have count := congrArg (fun t : Nat × Nat × Nat × Nat => t.2.2.2) coordinates
  have cells : SectionSymbolNames.read src l = .ok b.symbolCells := by
    change b.symbols.offset = e.offset at offset
    change b.symbols.count = field row .fileSize/24 at count
    change e.offset = field row .offset at origin
    simpa only [SectionSymbolNames.read,l,po,pn,offset,count,origin] using b.symbolCellsRead
  simp [RuntimeSymbolSelection.observeNames,selected,cells,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem useful_compact (placement : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp placement) watch) :
    ∃ result, TypedGapInsertion.realize src (some (.runpath,text)) = .ok result ∧
      RunpathChoice.Effect src result.val text ∧ ∃ names,
      RuntimeSymbolSelection.observeNames src = .ok names ∧
      RuntimeSymbolSelection.observeNames result.val = .ok names := by
  obtain ⟨result,ok,paths,names,old,new⟩ := useful_names placement u
  obtain ⟨b,a,_,_,_,_,_⟩ := result.property
  have compatible {f} (doc : Boundary f) :
      RuntimeSymbolSelection.observeNames f = (SelectedSymbols.observe f).map (List.map Prod.fst) := by
    rw [compact_read doc,symbols_read doc,doc.hashSymbols]
    simp [Except.map,List.map_map,Function.comp_def,SelectedSymbols.meaning]
  exact ⟨result,ok,paths,names,(compatible b).trans old,(compatible a).trans new⟩

end ElfDenotation.RehomeReferences
