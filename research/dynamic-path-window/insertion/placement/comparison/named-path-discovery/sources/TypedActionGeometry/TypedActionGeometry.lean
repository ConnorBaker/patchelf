import GapProgramAction
import SourceLoadValidity
import PoolLoadMapping
namespace ElfDenotation.GapProgramAction
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedDocument GapInsertion GapLoadGeometry GapLoadDesired

private theorem word_ok (h : n < 256^8) : word n = .ok ⟨n,h⟩ := by
  unfold word boundedWord
  rw [dite_eq_left h]
  rfl

private theorem dynamic_view (h : row rx rw relro ri wi li di poolSize dynSize backing i p = .ok t) :
    t.kind = p.kind ∧ (i = di → t.loadView = ⟨rw.offset.val-backing,rw.address.val-backing,dynSize,dynSize⟩) := by
  unfold row at h
  by_cases idx : i = di
  · subst i
    have fit (w : Word .elf64) : w.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le ..) w.isLt
    by_cases size : dynSize < 256^8
    · simp only [beq_self_eq_true,↓reduceIte,word_ok (fit _),word_ok size,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at h
      subst t
      exact ⟨rfl,fun _ => rfl⟩
    · have err : word dynSize = .error "edited scalar exceeds declared width" := by
        unfold word boundedWord
        rw [dite_eq_right size]
        rfl
      simp only [beq_self_eq_true,↓reduceIte,word_ok (fit _),err,Bind.bind,Except.bind,reduceCtorEq] at h
  · simp only [beq_iff_eq,idx,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    repeat' first | split at h | cases h
    all_goals exact ⟨rfl,fun e => (idx e).elim⟩

private theorem row_load (h : row rx rw relro ri wi li di poolSize dynSize backing i p = .ok t)
    (idyn : i ≠ di) (irel : i ≠ li)
    (rF : rw.fileSize.val+backing < 256^8) (rM : rw.memorySize.val+backing < 256^8)
    (xF : rx.fileSize.val+poolSize < 256^8) :
    t.address.val = (if i = wi then rw.address.val-backing else p.address.val) ∧
    t.offset.val = (if i = wi then rw.offset.val-backing else p.offset.val) ∧
    t.fileSize.val = (if i = wi then rw.fileSize.val+backing else if i = ri then rx.fileSize.val+poolSize else p.fileSize.val) ∧
    t.memorySize.val = (if i = wi then rw.memorySize.val+backing else if i = ri then rx.fileSize.val+poolSize else p.memorySize.val) := by
  have fit (w : Word .elf64) : w.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le ..) w.isLt
  simp only [row,beq_iff_eq,ite_eq_right idyn,ite_eq_right irel] at h
  by_cases w : i = wi
  · simp only [ite_eq_left w,word_ok (fit _),word_ok rF,word_ok rM,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at h
    subst t
    simp only [ite_eq_left w,and_self]
  · by_cases x : i = ri
    · simp only [ite_eq_right w,ite_eq_left x,word_ok xF,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at h
      subst t
      simp only [ite_eq_right w,ite_eq_left x,and_self]
    · simp only [ite_eq_right w,ite_eq_right x,Pure.pure,Except.pure,Except.ok.injEq] at h
      subst t
      simp only [ite_eq_right w,ite_eq_right x,and_self]

theorem action_geometry
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (action : rows rx rw relro ri wi li di (requestedPoolSize before mode path) (requestedDynamicSize before mode path)
      (sourceBacking true source before mode path rw relro wi li) before.image.programs = .ok programs)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    let backing := sourceBacking true source before mode path rw relro wi li
    let poolSize := requestedPoolSize before mode path
    List.Forall₂ (LoadShape rw rx wi ri backing poolSize) before.image.programs.zipIdx programs ∧
    programs.all (fun p => p.kind.val != 1 || (p.fileSize.val ≤ p.memorySize.val &&
      p.offset.val+p.fileSize.val ≤ source.size && p.address.val+p.memorySize.val ≤ 2^64)) = true ∧
    ∃ chosen, programs.filter (fun p => p.kind.val == 2) = [chosen] ∧
      chosen.offset.val = rw.offset.val-backing ∧ chosen.address.val = rw.address.val-backing ∧
      chosen.fileSize.val = requestedDynamicSize before mode path ∧ chosen.memorySize.val = requestedDynamicSize before mode path := by
  intro backing poolSize
  have old := List.mapM_eq_ok_iff_forall₂.mp action
  have dynRel := old.imp (S := fun (x : Program × Nat) t => t.kind = x.1.kind ∧
    (x.2 = di → t.loadView = ⟨rw.offset.val-backing,rw.address.val-backing,requestedDynamicSize before mode path,requestedDynamicSize before mode path⟩))
    (fun _ _ h => dynamic_view h)
  have filtered := List.rel_filter (p := fun (x : Program × Nat) => x.1.kind.val == 2) (q := fun (p : Program) => p.kind.val == 2)
    (fun _ _ h => by simp only [h.1]) dynRel
  rw [c.dynamicSelected] at filtered
  obtain ⟨chosen,choice⟩ := List.length_eq_one_iff.mp (by simpa using filtered.length_eq.symm)
  rw [choice] at filtered
  have view := (List.forall₂_cons.mp filtered).1.2 rfl
  have dynAt := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 2) c.dynamicSelected
  have relroAt := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 0x6474e552) c.relroSelected
  have other {p : Program} {i : Nat} (mem : (p,i) ∈ before.image.programs.zipIdx) (load : p.kind.val = 1) :
      i ≠ di ∧ i ≠ li := by
    have obs := List.mk_mem_zipIdx_iff_getElem?.mp mem
    constructor
    · rintro rfl
      have eq := Option.some.inj (obs.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp dynAt.1))
      simp_all
    · rintro rfl
      have eq := Option.some.inj (obs.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp relroAt.1))
      simp_all
  have rwSelected := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have rxSelected := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 5) c.rxSelected
  have rwKind : rw.kind.val = 1 := by simpa using (Bool.and_eq_true_iff.mp rwSelected.2).1
  have room := c.affine
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at room
  have rM : rw.memorySize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+40,_) (by simp [patchesWithBacking,backing])).1
  have rF : rw.fileSize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+32,_) (by simp [patchesWithBacking,backing])).1
  have xF : rx.fileSize.val+poolSize < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*ri+32,_) (by simp [patchesWithBacking,poolSize])).1
  have numeric := loadDesired_valid before rw rx wi ri backing poolSize rwKind
    (List.mk_mem_zipIdx_iff_getElem?.mp rwSelected.1) (List.mk_mem_zipIdx_iff_getElem?.mp rxSelected.1)
    room.1.1.1.1.1.2 room.1.1.1.1.2 rM xF (PoolLoadMapping.pool_fits c) poolNoWrap
  let valid (p : Program) := p.kind.val != 1 || (p.fileSize.val ≤ p.memorySize.val &&
      p.offset.val+p.fileSize.val ≤ source.size && p.address.val+p.memorySize.val ≤ 2^64)
  have both : List.Forall₂ (fun x t => LoadShape rw rx wi ri backing poolSize x t ∧ valid t = true)
      before.image.programs.zipIdx programs := by
    apply ((List.forall₂_and_left _ _).mpr ⟨(fun x (mem : x ∈ before.image.programs.zipIdx) => mem),old⟩).imp
    rintro ⟨p,i⟩ t ⟨mem,h⟩
    have kind := (dynamic_view h).1
    by_cases load : p.kind.val = 1
    · obtain ⟨nd,nl⟩ := other mem load
      obtain ⟨a,o,f,m⟩ := row_load h nd nl rF rM xF
      refine ⟨⟨kind,fun _ => ⟨a,o,f⟩⟩,?_⟩
      have values := numeric (p,i) mem load
      have cols := loadDesired_mapping_fields (item := (p,i)) (wi := wi) (ri := ri) load rF xF
      have memory := loadDesired_memory_field (item := (p,i)) (wi := wi) (ri := ri) load rM xF
      simp only [valid,kind,load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
      simpa only [cols.1,cols.2.1,cols.2.2,memory,a,o,f,m] using values
    · exact ⟨⟨kind,fun e => (load e).elim⟩,by simp [valid,kind,load]⟩
  refine ⟨both.imp (fun _ _ h => h.1),?_,chosen,choice,congrArg SegmentView.fileOffset view,
    congrArg SegmentView.virtualAddress view,congrArg SegmentView.fileSize view,congrArg SegmentView.memorySize view⟩
  apply List.all_eq_true.mpr
  intro t mem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  exact ((List.forall₂_iff_get.mp both).2 i (by rw [both.length_eq]; exact hi) hi).2
end ElfDenotation.GapProgramAction
