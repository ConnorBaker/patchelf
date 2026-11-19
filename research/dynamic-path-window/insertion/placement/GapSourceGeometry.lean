import GapInsertionSuccess
namespace ElfDenotation.GapSourceGeometry
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore GapInsertion UsefulConstruction

theorem selected_mem {ps : List Program} {test : Program → Bool}
    (selected : ps.zipIdx.filter (fun (p,_) => test p) = [(p,i)]) :
    (p,i) ∈ ps.zipIdx ∧ test p = true := by
  have member : (p,i) ∈ ps.zipIdx.filter (fun (p,_) => test p) := by simp [selected]
  simpa only [List.mem_filter] using member

theorem source_load_sizes (before : DirectBoundary.Boundary source) :
    ∀ p ∈ before.image.programs, p.kind.val = 1 → p.fileSize.val ≤ p.memorySize.val := by
  have read := (source_row_stages before).2.1
  by_cases valid : (before.image.programs.all fun row => row.kind.val != 1 ||
      (row.fileSize.val ≤ row.memorySize.val && row.offset.val+row.fileSize.val ≤ source.size &&
        row.address.val+row.memorySize.val ≤ 2^64)) = true
  · intro p member load
    have fact := List.all_eq_true.mp valid p member
    simp only [load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at fact
    exact fact.1.1
  · simp only [readDynamic,ElfDenotation.require,ite_eq_right valid,Bind.bind,Except.bind] at read
    cases read

variable (h : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got ss ps)
include h

 theorem rxAt : before.image.programs[ri]? = some rx :=
  List.mk_mem_zipIdx_iff_getElem?.mp (selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 5) h.rxSelected).1
 theorem rwAt : before.image.programs[wi]? = some rw :=
  List.mk_mem_zipIdx_iff_getElem?.mp (selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 6) h.rwSelected).1
 theorem otherRoles : ∀ p i, (p,i) ∈ before.image.programs.zipIdx →
    (i = di ∨ i = li) → p.kind.val ≠ 1 := by
  intro p i member role
  have observed := List.mk_mem_zipIdx_iff_getElem?.mp member
  rcases role with same | same
  · have selected := selected_mem (test := fun p => p.kind.val == 2) h.dynamicSelected
    have index := List.mk_mem_zipIdx_iff_getElem?.mp selected.1
    rw [same,index] at observed
    have eq := Option.some.inj observed
    subst p
    have kind : dyn.kind.val = 2 := by simpa using selected.2
    omega
  · have selected := selected_mem (test := fun p => p.kind.val == 0x6474e552) h.relroSelected
    have index := List.mk_mem_zipIdx_iff_getElem?.mp selected.1
    rw [same,index] at observed
    have eq := Option.some.inj observed
    subst p
    have kind : relro.kind.val = 0x6474e552 := by simpa using selected.2
    omega

 theorem addressRoom : requestedDynamicSize before mode path ≤ rw.address.val := by
  have affine := h.affine
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at affine
  exact affine.1.1.1.1.2
 theorem offsetRoom : requestedDynamicSize before mode path ≤ rw.offset.val := by
  have affine := h.affine
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at affine
  exact affine.1.1.1.1.1.2
 omit h in
 theorem dynamicPositive : 0 < requestedDynamicSize before mode path := by
  simp [requestedDynamicSize]
 theorem rwSize : rw.fileSize.val+requestedDynamicSize before mode path < 256^8 := by
  have bound := (h.scalarResources (before.image.header.phoff.val+56*wi+32,
      rw.fileSize.val+requestedDynamicSize before mode path) (by simp [patches,patchesWithBacking])).1
  simpa using bound
 theorem rxSize : rx.fileSize.val+requestedPoolSize before mode path < 256^8 := by
  have bound := (h.scalarResources (before.image.header.phoff.val+56*ri+32,
      rx.fileSize.val+requestedPoolSize before mode path) (by simp [patches,patchesWithBacking])).1
  simpa using bound
 theorem memoryApart : ∀ p ∈ before.image.programs, p.kind.val = 1 →
    apart (rw.address.val-requestedDynamicSize before mode path) (requestedDynamicSize before mode path)
      p.address.val p.memorySize.val = true := by
  intro p member load
  have fact := List.all_eq_true.mp h.memoryWindows p member
  simp only [load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at fact
  exact fact.2
 theorem memoryGap : ∀ p ∈ before.image.programs, p.kind.val = 1 → 0 < p.fileSize.val →
    p.address.val+p.memorySize.val ≤ rw.address.val-requestedDynamicSize before mode path ∨
    rw.address.val-requestedDynamicSize before mode path+requestedDynamicSize before mode path ≤ p.address.val := by
  intro p member load positive
  have apart := memoryApart h p member load
  have size := source_load_sizes before p member load
  have width : 0 < requestedDynamicSize before mode path := dynamicPositive
  simp only [GapInsertion.apart,decide_eq_true_eq] at apart
  omega
 theorem poolGap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤
      rw.address.val-requestedDynamicSize before mode path ∨
    rw.address.val-requestedDynamicSize before mode path+requestedDynamicSize before mode path ≤
      rx.address.val+rx.fileSize.val := by
  have apart := h.regionsSeparate
  have width : 0 < requestedDynamicSize before mode path := dynamicPositive
  have pool : 0 < requestedPoolSize before mode path := by
    simp [requestedPoolSize,SharedDocument.pathTexts,SharedDocument.textBytes]
    omega
  simp only [Bool.and_eq_true,GapInsertion.apart,decide_eq_true_eq] at apart
  omega
 theorem dynamicFits : rw.offset.val-requestedDynamicSize before mode path+requestedDynamicSize before mode path ≤ source.size := by
  have gap := h.gaps
  simp only [Bool.and_eq_true,freeGap,decide_eq_true_eq] at gap
  exact gap.2.1.1.1.1.1
end ElfDenotation.GapSourceGeometry
