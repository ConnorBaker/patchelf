import PlacedHeaderReadback
import SourceProgramReadback
import BackedSectionCapacity
import ProgramPlacementReadback
import BackingDynamicReadback
import PreparedTail
import PlacedSectionKinds
import PairedHeaderFields
import PlacementUpdateReadback

namespace ElfDenotation.PreparedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore DirectBoundary IsolatedLoad

private theorem section_at {header : HeaderValues .elf64} (read : SectionVersions.readSections target order header = .ok rows)
    (inside : i < rows.length) :
    ((Schema.readRow order (sectionTable .elf64) (header.shoff.val+i*64)).run target).value = .ok rows[i] := by
  unfold SectionVersions.readSections at read
  simp only [Bind.bind,Except.bind] at read
  split at read
  · cases read
  · have relation := List.mapM_eq_ok_iff_forall₂.mp read
    have count : header.shnum.val = rows.length := by simpa using relation.length_eq
    simpa using relation.get (i := i) (by simpa [count] using inside) inside

/-- Starting at the emitted ELF header, the runtime reader sees the source tail.
The section table designates the same destination and its backed extent. -/
theorem realizes_headers_and_tail (src : Buffer) (before : Boundary src) (rw : Program)
    (rwMember : rw ∈ before.image.programs) (rwLoad : rw.kind.val = 1)
    (phAfter : 64 ≤ before.image.header.phoff.val) (shAfter : 64 ≤ before.image.header.shoff.val)
    (sinkFits : sink < 256^8)
    (tags : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true)
    (tight : FixedRootRemoval.tightExtent before.image.dynamic.rows.length
      before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true)
    (starts : rw.offset.val ≤ before.image.layout.program.offset.val)
    (covered : before.image.layout.program.offset.val+before.image.layout.program.fileSize.val ≤
      rw.offset.val+rw.fileSize.val)
    (vaStarts : rw.address.val ≤ before.image.layout.program.address.val)
    (affine : before.image.layout.program.offset.val-rw.offset.val =
      before.image.layout.program.address.val-rw.address.val)
    (tables : SeparateTables before.image)
    (phBound : before.image.header.phoff.val+56*before.image.programs.length ≤ src.size)
    (shBound : before.image.header.shoff.val+64*before.image.sections.rows.length ≤ src.size)
    (bodyFits : rw.offset.val+rw.fileSize.val ≤ src.size) (placed : src.size ≤ sink)
    (affordable : sink+rw.fileSize.val ≤ budget)
    (good : GoodOffsets src.size (offsetFields before.image rw sink))
    (apart : (offsetFields before.image rw sink).Pairwise (fun a b => a.1+8 ≤ b.1 ∨ b.1+8 ≤ a.1)) :
    let dest := sink+(before.image.layout.program.offset.val-rw.offset.val)
    ∃ target i, prepare src before rw sink budget = .ok target ∧
      runtimeHeader target.val = .ok (before.image.order,before.image.header) ∧
      ((do let (order, h) ← runtimeHeader target.val
           let ps ← readPrograms target.val order h
           readDynamic target.val order ps) = .ok before.image.dynamic.rows.tail) ∧
      before.image.programs[i]? = some before.image.layout.program ∧
      (((readProgram ⟨.elf64,before.image.order⟩ (before.image.header.phoff.val+56*i)).run target.val).value.map
        (fun row => row.offset.val)) = .ok dest ∧
      (∃ rows selected, SectionVersions.readSections target.val before.image.order before.image.header = .ok rows ∧
        rows.map (fun r => SectionVersions.field r .kind) =
          before.image.sections.rows.map (fun r => SectionVersions.field r .kind) ∧
        rows[before.image.layout.binding.index]? = some selected ∧
        SectionVersions.field selected .offset = dest ∧
        SectionVersions.field selected .fileSize =
          (if SectionVersions.field before.image.layout.sectionRow .fileSize ≤
              rw.offset.val+rw.fileSize.val-before.image.layout.program.offset.val then
            SectionVersions.field before.image.layout.sectionRow .fileSize
          else before.image.layout.program.fileSize.val)) ∧
      dynamicPrefix target.val before.image.order dest
        (before.image.layout.program.fileSize.val/16) = .ok before.image.dynamic.rows.tail := by
  dsimp only
  have member : before.image.layout.program ∈ before.image.programs := by
    apply List.mem_of_mem_filter (p := fun row => row.kind.val == 2)
    rw [before.image.layout.programSelected]
    simp
  obtain ⟨i,index⟩ := List.getElem?_of_mem member
  have moves : movedProgramOffset rw before.image.layout.program sink =
      some (sink+(before.image.layout.program.offset.val-rw.offset.val)) := by
    simp [movedProgramOffset,starts,covered,vaStarts,affine]
  obtain ⟨ph,sh⟩ := paired_dynamic_fields before.image rw index moves
  obtain ⟨edited,edit,size⟩ := FixedRootRemoval.success src before tags tight (by omega)
  obtain ⟨plan,make,writes⟩ := makePlacement_readback (order := before.image.order) src edited
    rw.offset.val rw.fileSize.val sink budget _ (size ▸ bodyFits) placed affordable good apart
  let target := emit before.image.order plan
  have prepared : prepare src before rw sink budget = .ok ⟨target,within_budget plan⟩ := by
    simp [prepare, edit, make, target, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨other,prepared',walk⟩ := realizes_tail src before rw tags tight starts covered bodyFits placed affordable good
  rw [prepared] at prepared'
  cases prepared'
  have read (x) (hx : x ∈ offsetFields before.image rw sink) :
      ((readNatural before.image.order 8 x.1).run target).value = .ok x.2 := by
    have word := writes x hx
    have natural := congrArg (Except.map UInt64.toNat) word
    have small := (good x hx).2
    simp only [readNatural,GrowRead.value_bind]
    cases h : ((GrowRead.readSpan (⟨x.1⟩ : Span 8)).run target).value with
    | error e => simp [target] at h; simp [h,Except.map] at natural
    | ok bytes =>
      simp [target] at h
      change Except.ok ((scalar before.image.order 8) bytes).val = _
      apply congrArg Except.ok
      have codec : ((scalar64 before.image.order) bytes).toNat = ((scalar before.image.order 8) bytes).val := by rfl
      rw [← codec]
      simpa [h, Except.map, UInt64.toNat_ofNat, Nat.mod_eq_of_lt small] using natural
  have growth : src.size ≤ target.size := by
    change src.size ≤ plan.sink+plan.width
    have := plan.placed
    omega
  obtain ⟨p, made, programs⟩ := makePlacement_readPrograms before.image rw before.programsRead phBound tables
    (size ▸ bodyFits) placed affordable good apart
  rw [make] at made
  cases made
  obtain ⟨_,width,destination⟩ := coordinates plan make
  have backed : sink+rw.fileSize.val ≤ target.size := by
    change sink+rw.fileSize.val ≤ plan.sink+plan.width
    rw [width,destination]
  have header := placed_runtimeHeader before rw plan make phAfter shAfter (by omega)
  have destFits := (good _ ph).2
  have dynamic := BackingMapping.readDynamic_programs before target rw rwMember rwLoad starts covered
    vaStarts affine growth backed sinkFits destFits walk
  have pi := (List.getElem?_eq_some_iff.mp index).1
  have si := (List.getElem?_eq_some_iff.mp before.image.layout.sectionSelected).1
  have pf : before.image.header.phoff.val+56*i+56 ≤ target.size := by omega
  have sf : before.image.header.shoff.val+64*before.image.layout.binding.index+64 ≤ target.size := by omega
  obtain ⟨rows,tableRead,kinds⟩ := placed_section_kinds before rw plan make tables
  have lengthEq := congrArg List.length kinds
  simp only [List.length_map] at lengthEq
  have inside : before.image.layout.binding.index < rows.length := lengthEq ▸ si
  have site := section_at tableRead inside
  rw [Nat.mul_comm _ 64] at site
  have offset := (readSection_offset _ _ _ sf).trans (read _ sh)
  rw [site] at offset
  refine ⟨_,i,prepared,header,by simpa [target,header,programs,Bind.bind,Except.bind] using dynamic,index,(readProgram_offset _ _ _ pf).trans (read _ ph),
    ⟨rows,_,tableRead,kinds,List.getElem?_eq_getElem inside,Except.ok.inj offset,?_⟩,walk⟩
  split
  next fits =>
    have actualSize := placed_section_capacity before rw plan make tables fits
    rw [show emit before.image.order plan = target from rfl, site] at actualSize
    exact Except.ok.inj actualSize
  next outside =>
    have wide := Nat.lt_of_not_ge outside
    have actualSize := (readSection_size _ _ _ sf).trans (read _ (section_window before.image rw moves wide).1)
    rw [site] at actualSize
    exact Except.ok.inj actualSize

end ElfDenotation.PreparedRemoval
