import RehomeSymbolSelection
import RemovalPlans
namespace ElfDenotation.RehomeReferences
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SectionVersions NameOnly.RuntimeCore
open UsefulConstruction DirectBoundary SharedDocument TypedGapInsertion GapInsertion

theorem symbol_context (b : Boundary src) :
    ∃ ctx : SymbolRunpathChoice.Context src,
      ctx.runtime.header = b.image.header ∧
      ctx.layout.poolOffset = b.image.dynamic.pool.offset ∧
      ctx.layout.poolSize = b.image.dynamic.pool.size ∧
      ctx.layout.offset = b.symbols.offset ∧ ctx.layout.count = b.symbols.count ∧
      ctx.cells = b.symbolCells := by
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
  have offset := congrArg (fun t : Nat × Nat × Nat × Nat => t.2.2.1) coordinates
  have count := congrArg (fun t : Nat × Nat × Nat × Nat => t.2.2.2) coordinates
  have cells : SectionSymbolNames.read src l = .ok b.symbolCells := by
    change b.symbols.offset = e.offset at offset
    change b.symbols.count = field row .fileSize/24 at count
    change e.offset = field row .offset at origin
    simpa only [SectionSymbolNames.read,l,po,pn,offset,count,origin] using b.symbolCellsRead
  refine ⟨⟨rt,address,l,b.symbolCells,runtime,addr,elected,checked,cells⟩,rfl,?_,?_,?_,?_,rfl⟩
  · exact po
  · exact pn
  · dsimp [l]; exact origin.symm.trans offset.symm
  · dsimp [l]; exact count.symm

theorem constructed_symbol_coordinates
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (doc : DocumentResources c) (syms : SymbolResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (b : Boundary (w.emit source)) :
    b.symbols.offset = before.symbols.offset ∧ b.symbols.count = before.symbols.count := by
  obtain ⟨w',schedule',_,prep,_,comp,_,image,read,_,_,shape,sections,rows,_,pool,_,_,_⟩ := construct_document c doc
  have same : w' = w := Except.ok.inj (schedule'.symm.trans scheduled)
  subst w'
  have images : image = b.image := Except.ok.inj (read.symm.trans b.imageRead)
  subst image
  obtain ⟨table,select,_,_,off,count⟩ := named_symbol_select c syms doc.separate doc.fileWord w scheduled
    b.image shape prep.property comp.toRenderedDynamic rows sections pool
  have sameTable : table = b.symbols := Except.ok.inj (select.symm.trans b.symbolsRead)
  subst table
  exact ⟨off,count⟩

/-- Source-only clearance for the actual leading-removal write range. -/
def SymbolClear (before : Boundary source) (d p : Location) (width : Nat) : Bool :=
  decide (RuntimeTrailingRemoval.Apart before.image.header.shoff.val
    (before.image.header.shnum.val*64) d.offset width) &&
  SymbolObservation.dataClear p.offset before.symbols.offset before.symbols.count before.symbolCells
    [(d.offset,width)]

theorem constructed_symbol_clear
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (doc : DocumentResources c) (syms : SymbolResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (b : Boundary (w.emit source)) (d p : Location) (width : Nat)
    (header : b.image.header = before.image.header)
    (pool : b.image.dynamic.pool.offset = p.offset)
    (cells : b.symbolCells = before.symbolCells)
    (resources : SymbolClear before d p width = true) :
    ∃ ctx : SymbolRunpathChoice.Context (w.emit source),
      ctx.cells = before.symbolCells ∧ SymbolRunpathChoice.clear ctx [(d.offset,width)] = true := by
  obtain ⟨ctx,ch,cp,_,co,cn,cc⟩ := symbol_context b
  obtain ⟨off,count⟩ := constructed_symbol_coordinates c doc syms w scheduled b
  refine ⟨ctx,cc.trans cells,?_⟩
  simpa only [SymbolRunpathChoice.clear,List.all_cons,List.all_nil,Bool.and_true,
    ch,header,cp,pool,co,off,cn,count,cc,cells,SymbolClear] using resources

theorem constructed_first_clear
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (doc : DocumentResources c) (syms : SymbolResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (b : Boundary (w.emit source)) (d p : Location) (width : Nat)
    (header : b.image.header = before.image.header)
    (pool : b.image.dynamic.pool.offset = p.offset)
    (cells : b.symbolCells = before.symbolCells)
    (offset : b.image.layout.program.offset.val = d.offset)
    (length : b.image.layout.program.fileSize.val-16 = width)
    (resources : SymbolClear before d p width = true) :
    ∃ ctx : SymbolRunpathChoice.Context (w.emit source),
      ctx.cells = before.symbolCells ∧ SymbolRunpathChoice.clear ctx (CommonRemoval.firstWrites b) = true := by
  simpa only [CommonRemoval.firstWrites,offset,length] using
    constructed_symbol_clear c doc syms w scheduled b d p width header pool cells resources

end ElfDenotation.RehomeReferences
