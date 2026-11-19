import GapLoadGeometry
namespace ElfDenotation.PoolLoadMapping
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedLoadGeometry GapInsertion GapLoadGeometry

/-- Positive selection of the grown RX LOAD follows from source placement facts
and the SAME four-field emitted-PHT correspondence used by DYNAMIC. -/
theorem mapped_pool
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (shape : List.Forall₂ (LoadShape rw rx wi ri
      (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx qs) :
    mapped (segments qs) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path) =
      .ok (rx.offset.val+rx.fileSize.val) := by
  let backing := sourceBacking true source before mode path rw relro wi li
  let size := requestedPoolSize before mode path
  let start := rx.address.val+rx.fileSize.val
  have positive : 0 < size := by
    simp [size,requestedPoolSize,SharedDocument.pathTexts,SharedDocument.textBytes]
    omega
  have rxMem := GapSourceGeometry.selected_mem
    (test := fun p => p.kind.val == 1 && p.flags.val == 5) c.rxSelected
  have rwMem := GapSourceGeometry.selected_mem
    (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have rxAt := List.mk_mem_zipIdx_iff_getElem?.mp rxMem.1
  have rwAt := List.mk_mem_zipIdx_iff_getElem?.mp rwMem.1
  have rxGood : rx.kind.val = 1 ∧ rx.flags.val = 5 := by simpa using rxMem.2
  have rwGood : rw.kind.val = 1 ∧ rw.flags.val = 6 := by simpa using rwMem.2
  have indices : ri ≠ wi := by
    intro equal
    have observed := rxAt
    rw [equal,rwAt] at observed
    have same := congrArg (fun p : Program => p.flags.val) (Option.some.inj observed)
    omega
  have oldApart (p : Program) (member : p ∈ before.image.programs) (load : p.kind.val = 1) :
      apart start size p.address.val p.memorySize.val = true := by
    have fact := List.all_eq_true.mp c.memoryWindows p member
    simp only [load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at fact
    exact fact.1
  have newApart : apart start size (rw.address.val-backing) (requestedDynamicSize before mode path) = true :=
    by
      have separate := c.regionsSeparate
      simp only [Bool.and_eq_true] at separate
      exact separate.2
  have budget : backing ≤ requestedDynamicSize before mode path := c.budget rfl
  have room : backing ≤ rw.address.val := by
    have affine := c.affine
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at affine
    dsimp only [backing]
    omega
  have pairwise : List.Forall₂ (fun item q =>
      candidate start size q = (item.1.kind.val == 1 && item.1.flags.val == 5) ∧
      ((item.1.kind.val == 1 && item.1.flags.val == 5) = true →
        q.offset.val+(start-q.address.val) = rx.offset.val+rx.fileSize.val)) before.image.programs.zipIdx qs := by
    apply List.forall₂_iff_get.mpr
    refine ⟨shape.length_eq, ?_⟩
    intro j hj hk
    have member := List.getElem_mem hj
    have given := (List.forall₂_iff_get.mp shape).2 j hj hk
    simp only [List.get_eq_getElem] at given ⊢
    generalize itemEq : before.image.programs.zipIdx[j] = item at member given ⊢
    rcases item with ⟨p,i⟩
    generalize qEq : qs[j] = q at given ⊢
    simp only [LoadShape] at given
    obtain ⟨kind,fields⟩ := given
    have sameAt (j : Nat) (r : Program) (slot : before.image.programs[j]? = some r) (eq : i = j) : p = r := by
      have seen := List.mk_mem_zipIdx_iff_getElem?.mp member
      rw [eq,slot] at seen
      exact Option.some.inj seen.symm
    by_cases hit : i = ri
    · have same := sameAt ri rx rxAt hit
      subst p
      have other : ri ≠ wi := indices
      obtain ⟨addr,off,width⟩ := fields rxGood.1
      simp only [hit,other,↓reduceIte] at addr off width
      simp [candidate,kind,rxGood.1,rxGood.2,addr,off,width,start,size,Nat.add_assoc]
    have rejected : (p.kind.val == 1 && p.flags.val == 5) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have accepted : (p,i) ∈ before.image.programs.zipIdx.filter (fun item => item.1.kind.val == 1 && item.1.flags.val == 5) := List.mem_filter.mpr ⟨member,yes⟩
      rw [c.rxSelected] at accepted
      exact hit (congrArg Prod.snd (List.mem_singleton.mp accepted))
    rw [rejected]
    refine ⟨?_,by simp⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    have facts : q.kind.val = 1 ∧ q.address.val ≤ start ∧ start+size ≤ q.address.val+q.fileSize.val := by
      simpa [candidate,and_assoc] using yes
    have load : p.kind.val = 1 := by simpa [kind] using facts.1
    obtain ⟨addr,off,width⟩ := fields load
    have oldSize := GapSourceGeometry.source_load_sizes before p (List.fst_mem_of_mem_zipIdx member) load
    have apartOld := oldApart p (List.fst_mem_of_mem_zipIdx member) load
    simp only [GapInsertion.apart,decide_eq_true_eq] at apartOld
    by_cases writable : i = wi
    · have same := sameAt wi rw rwAt writable
      subst p
      simp only [writable,↓reduceIte] at addr off width
      have apartNew := newApart
      simp only [GapInsertion.apart,decide_eq_true_eq] at apartNew
      change q.address.val = rw.address.val-backing at addr
      change q.fileSize.val = rw.fileSize.val+backing at width
      omega
    · simp only [writable,hit,↓reduceIte] at addr off width
      omega
  rw [mapped_offsets]
  have offsets := offsets_transport pairwise
  change uniqueOffset (mappingOffsets qs start size) = .ok (rx.offset.val+rx.fileSize.val) at ⊢ -- unfold unique selector below
  rw [offsets]
  simp [c.rxSelected,uniqueOffset]

/-- The source reservation already bounds the complete relocated pool in-file. -/
theorem pool_fits
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    rx.offset.val+rx.fileSize.val+requestedPoolSize before mode path ≤ source.size := by
  have gap := c.gaps
  simp only [Bool.and_eq_true,freeGap,decide_eq_true_eq] at gap
  omega

end ElfDenotation.PoolLoadMapping
