import StrippedRemovalSource
import GapHeaderReadback
import SharedPoolReadback
namespace ElfDenotation.StrippedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction SharedLoadGeometry GapInsertion TrailingPathRemoval

private theorem tables {before : DirectBoundary.Boundary src} (g : Resources before kept last)
    (sz : dst.size=src.size) (frame : ∀ i, i < position before kept.length ∨ position before kept.length+8 ≤ i →
        dst.byte i = src.byte i) :
    runtimeHeader dst = .ok (before.image.order,before.image.header) ∧
    readPrograms dst before.image.order before.image.header = .ok before.image.programs := by
  have head := runtimeHeader_of_bytes before sz (source_header_fits before)
    (fun i => frame i.val (Or.inl (i.isLt.trans_le g.header)))
  have ps : readPrograms dst before.image.order before.image.header = .ok before.image.programs := by
    rw [ProgramTableMeaning.runtime_table head]
    have eq := (ProgramTableMeaning.runtime_table (source_row_stages before).1).symm.trans before.programsRead
    rw [←eq]
    apply congrArg Except.ok
    apply List.map_congr_left
    intro i hi
    have inside := List.mem_range.mp hi
    unfold ProgramTableMeaning.row
    apply congrArg (programInterpret _)
    funext j
    apply frame
    have hj : j.val < 56 := j.isLt
    rcases g.pht with h|h <;> omega
  exact ⟨head,ps⟩

private theorem tableRows {before : DirectBoundary.Boundary src} (sz : dst.size=src.size)
    (walked : dynamicPrefix dst before.image.order before.image.layout.program.offset.val
      (before.image.layout.program.fileSize.val/16) = .ok kept) :
    readDynamic dst before.image.order before.image.programs = .ok kept := by
  obtain ⟨old,mapped,origin,_,sizeRel⟩ := source_dynamic_extent before
  have fields := mapExtent_fields mapped
  let fresh : Extent dst before.image.programs := ⟨old.address,old.offset,old.size,old.noWrap,old.mapping,sz ▸ old.fits⟩
  have em := mapExtent_complete fresh
  change mapExtent dst before.image.programs old.address old.size = .ok fresh at em
  rw [fields.1,fields.2] at em
  have valid : before.image.programs.all (fun p => p.kind.val != 1 || (p.fileSize.val ≤ p.memorySize.val &&
      p.offset.val+p.fileSize.val ≤ src.size && p.address.val+p.memorySize.val ≤ 2^64)) = true := by
    by_contra invalid
    have read := (source_row_stages before).2.1
    simp only [readDynamic,require,ite_eq_right invalid,Bind.bind,Except.bind] at read
    cases read
  simp only [readDynamic,sz,valid,require,↓reduceIte,before.image.layout.programSelected,
    pure,Except.pure,Bind.bind,Except.bind,sizeRel,decide_true,em]
  simpa only [fresh,origin,beq_self_eq_true,↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind,
    fields.2,show rowSize (dynamic .elf64)=16 from rfl] using walked

theorem wire (before : DirectBoundary.Boundary src) (g : Resources before kept last) :
    let off := position before kept.length
    ∃ fit : off+16 ≤ src.size, TrailingPathRemoval.construct src before = .ok (emit src before.image.order off last fit) ∧
      ∀ i, i < off ∨ off+8 ≤ i → (emit src before.image.order off last fit).byte i = src.byte i := by
  intro off
  obtain ⟨_,walk⟩ := source_dynamic_prefix before
  have inside : kept.length < before.image.dynamic.rows.length := by rw [g.rows]; simp
  have row := dynamicPrefix_row walk kept.length inside
  rw [show before.image.dynamic.rows[kept.length] = last from by simp [g.rows]] at row
  have fit : off+16 ≤ src.size := (source_row_wire _ _ _ _ _ row).1
  let dst := emit src before.image.order off last fit
  have frame (i : Nat) (h : i < off ∨ off+8 ≤ i) : dst.byte i=src.byte i := emit_tag_frame row i h
  have all : kept.reverse.all (fun r => r.1.val != 15 && r.1.val != 29) = true := by
    simp only [List.all_eq_true,List.mem_reverse,Bool.and_eq_true,bne_iff_ne]
    exact g.unique
  have built : TrailingPathRemoval.construct src before = .ok dst := by
    simp only [TrailingPathRemoval.construct,g.rows,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.length_reverse,all]
    rcases g.path with path|path <;> simp [path,require,show before.image.layout.program.offset.val+kept.length*16+16 ≤ src.size from fit,Pure.pure,Except.pure,Bind.bind,Except.bind,dst,off,position]
  exact ⟨fit,built,frame⟩

theorem runtime_rows (before : DirectBoundary.Boundary src) (g : Resources before kept last)
    :
    let off := position before kept.length
    ∃ dst, TrailingPathRemoval.construct src before = .ok dst ∧ dst.size = src.size ∧
      runtimeHeader dst = .ok (before.image.order,before.image.header) ∧
      readPrograms dst before.image.order before.image.header = .ok before.image.programs ∧
      readDynamic dst before.image.order before.image.programs = .ok kept ∧
      ∀ i, i < off ∨ off+8 ≤ i → dst.byte i = src.byte i := by
  intro off
  obtain ⟨fit,built,frame⟩ := wire before g
  let dst := emit src before.image.order off last fit
  have sz : dst.size=src.size := emit_size
  have inside : kept.length < before.image.dynamic.rows.length := by rw [g.rows]; simp
  have enough := (source_dynamic_terminal before).1
  have walked := emit_kept before kept last g.rows fit (before.image.layout.program.fileSize.val/16) (inside.trans enough)
  obtain ⟨header,ps⟩ := tables g sz frame
  exact ⟨dst,built,sz,header,ps,tableRows (before := before) sz walked,frame⟩
end ElfDenotation.StrippedRemoval
