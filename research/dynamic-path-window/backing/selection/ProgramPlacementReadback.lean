import ProgramOffsetProjection
import ProgramFieldGeometry
import ProgramListReadback
namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedFormat SharedDocument
private theorem readProgram_untouched (p : Placement source edited budget)
    (observed : ((readProgram ⟨.elf64,order⟩ base).run source).value = .ok row)
    (fits : base+56 ≤ source.size)
    (apart : ∀ u ∈ p.updates, u.atByte+8 ≤ base ∨ base+56 ≤ u.atByte) :
    ((readProgram ⟨.elf64,order⟩ base).run (emit order p)).value = .ok row := by
  have growth : source.size ≤ (emit order p).size := by
    change source.size ≤ p.sink+p.width
    exact Nat.le_trans p.placed (Nat.le_add_right _ _)
  have replay := GrowRead.replay (readProgram ⟨.elf64,order⟩ base) source (emit order p) row observed growth
  have bytes : ∀ i ∈ ((readProgram ⟨.elf64,order⟩ base).run source).support,
      source.byte i = (emit order p).byte i := by
    intro i mem
    have support : i ∈ ((Schema.readRow order (program .elf64) base).run source).support := by
      cases first : ((Schema.readRow order (program .elf64) base).run source).value <;>
        simpa [readProgram,Functor.map,GrowRead.instMonad,GrowRead.bind,GrowRead.bindRun,first,GrowRead.pure] using mem
    have loc := Schema.readRow_support order (program .elf64) base source i support
    have endRow : i < base+56 := by exact loc.2
    symm
    apply retained_byte p (by omega)
    intro u member
    rcases apart u member with h | h <;> omega
  rw [replay bytes]
  exact observed

/-- Actual source-derived PHT updates, including rows which remain unchanged. -/
theorem makePlacement_readPrograms (image : Image) (w : Program)
    (sourceRead : readPrograms source image.order image.header = .ok image.programs)
    (phtFits : image.header.phoff.val+56*image.programs.length ≤ source.size)
    (tables : SeparateTables image)
    (hs : old+width ≤ edited.size) (hp : source.size ≤ sink) (hb : sink+width ≤ budget)
    (good : GoodOffsets source.size (offsetFields image w sink))
    (apart : (offsetFields image w sink).Pairwise (fun a b => a.1+8 ≤ b.1 ∨ b.1+8 ≤ a.1)) :
    ∃ p, makePlacement source edited old width sink budget (offsetFields image w sink) = .ok p ∧
      readPrograms (emit image.order p) image.order image.header =
        .ok (BackingMapping.programs image.programs w sink) := by
  let fields := offsetFields image w sink
  let updates := fields.attach.map fun x =>
    (⟨x.val.1,(good x.val x.property).1,UInt64.ofNat x.val.2⟩ : OffsetUpdate source.size)
  let p : Placement source edited budget := ⟨old,width,sink,hs,hp,hb,updates⟩
  refine ⟨p,?_,?_⟩
  · simp [makePlacement,hs,hp,hb,good,p,updates,fields]
    rfl
  have updateSource : ∀ u ∈ p.updates, ∃ x ∈ fields, u.atByte = x.1 ∧ u.value = UInt64.ofNat x.2 := by
    intro u member
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
    exact ⟨x.val,x.property,rfl,rfl⟩
  have updateApart : p.updates.Pairwise (fun a b => a.atByte+8 ≤ b.atByte ∨ b.atByte+8 ≤ a.atByte) := by
    have lifted : fields.attach.Pairwise (fun a b => a.val.1+8 ≤ b.val.1 ∨ b.val.1+8 ≤ a.val.1) := by
      have h : (fields.attach.map Subtype.val).Pairwise (fun a b => a.1+8 ≤ b.1 ∨ b.1+8 ≤ a.1) := by simpa only [List.attach_map_subtype_val] using apart
      simpa only [List.pairwise_map] using h
    simpa only [p,updates,List.pairwise_map] using lifted
  apply BackingMapping.readPrograms_of_rows source _ image.order image.header image.programs w sink sourceRead
  intro i hi
  let row := image.programs[i]
  let base := image.header.phoff.val+i*56
  have atRow : image.programs[i]? = some row := List.getElem?_eq_getElem hi
  have rowFits : base+56 ≤ source.size := by dsimp [base]; omega
  have sourceRows := List.mapM_eq_ok_iff_forall₂.mp sourceRead
  have count : image.header.phnum.val = image.programs.length := by simpa using sourceRows.length_eq
  have observed : ((readProgram ⟨.elf64,image.order⟩ base).run source).value = .ok row := by
    have h := sourceRows.get (by simpa [count] using hi) hi
    simpa only [List.get_eq_getElem,List.getElem_range,base,row,show rowSize (program .elf64) = 56 from rfl] using h
  have frame (x) (member : x ∈ fields) := program_field_frame image w row atRow tables member
  cases moved : movedProgramOffset w row sink with
  | none =>
    have outside : ∀ u ∈ p.updates, u.atByte+8 ≤ base ∨ base+56 ≤ u.atByte := by
      intro u member
      obtain ⟨x,hx,position,_⟩ := updateSource u member
      have f := frame x hx
      simp only [moved,reduceCtorEq,and_false,or_false] at f
      dsimp [base] at *
      omega
    have result := readProgram_untouched p observed rowFits outside
    simpa [BackingMapping.programs,List.getElem_map,moved,base,row] using result
  | some dest =>
    have own : (base+8,dest) ∈ fields := by
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      refine ⟨(row,i),List.mk_mem_zipIdx_iff_getElem?.mpr atRow,?_⟩
      simp [moved,base,Nat.mul_comm]
    let selected : OffsetUpdate source.size := ⟨base+8,(good _ own).1,UInt64.ofNat dest⟩
    have selectedMem : selected ∈ p.updates := by
      apply List.mem_map.mpr
      exact ⟨⟨(base+8,dest),own⟩,List.mem_attach _ _,rfl⟩
    have other : ∀ u ∈ p.updates, u ≠ selected → u.atByte+8 ≤ base ∨ base+56 ≤ u.atByte := by
      intro u member different
      obtain ⟨x,hx,position,value⟩ := updateSource u member
      rcases frame x hx with left | right | ⟨same,which⟩
      · left; dsimp [base]; omega
      · right; dsimp [base]; omega
      · have destEq : x.2 = dest := by simpa [moved] using which.symm
        have eq : u = selected := by cases u; simp_all [selected,base,Nat.mul_comm]
        exact False.elim (different eq)
    have fit : (⟨base⟩ : Span (rowSize (program .elf64))).Fits source := rowFits
    have result := readProgram_isolatedEmit p image.order base row fit observed selected selectedMem rfl updateApart other
    have wordEq : (UInt64.ofNat dest).toFin = (⟨dest % (256^8),Nat.mod_lt _ (by decide)⟩ : Word .elf64) := by
      apply Fin.ext
      rfl
    simpa only [BackingMapping.programs,List.getElem_map,moved,selected,ProgramFields.reoffset,wordEq,base,row] using result
end ElfDenotation.IsolatedLoad
