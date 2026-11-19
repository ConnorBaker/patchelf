import GapSourceGeometry
namespace ElfDenotation.GapLoadGeometry
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry GapInsertion

def LoadShape (rw rx : Program) (wi ri backing poolSize : Nat) (item : Program × Nat) (q : Program) : Prop :=
  q.kind = item.1.kind ∧ (item.1.kind.val = 1 →
    q.address.val = (if item.2 = wi then rw.address.val-backing else item.1.address.val) ∧
    q.offset.val = (if item.2 = wi then rw.offset.val-backing else item.1.offset.val) ∧
    q.fileSize.val = (if item.2 = wi then rw.fileSize.val+backing else
      if item.2 = ri then rx.fileSize.val+poolSize else item.1.fileSize.val))

theorem offsets_transport {xs : List α} {ys : List Program} {test : α → Bool}
    (same : List.Forall₂ (fun item q =>
      candidate address width q = test item ∧
      (test item = true →
        q.offset.val+(address-q.address.val) = offset)) xs ys) :
    mappingOffsets ys address width =
      (xs.filter test).map (fun _ => offset) := by
  induction same with
  | nil => rfl
  | @cons item q xs ys head tail ih =>
    simp only [mappingOffsets,List.filter_cons,head.1]
    split
    · rename_i hit
      simpa only [List.map_cons,head.2 hit,mappingOffsets] using congrArg (List.cons offset) ih
    · simpa only [mappingOffsets] using ih

/-- Four LOAD fields only; non-LOAD payload fields are unrestricted. -/
theorem mapping (ps qs : List Program) (rw rx : Program) (wi ri backing poolSize width : Nat)
    (shape : List.Forall₂ (LoadShape rw rx wi ri backing poolSize) ps.zipIdx qs)
    (selected : ps.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) = [(rw,wi)])
    (rxAt : ps[ri]? = some rx)
    (sizes : ∀ p ∈ ps, p.kind.val = 1 → p.fileSize.val ≤ p.memorySize.val)
    (gap : ∀ p ∈ ps, p.kind.val = 1 → p ≠ rw → 0 < p.fileSize.val →
      p.address.val+p.memorySize.val ≤ rw.address.val-backing ∨
        rw.address.val-backing+width ≤ p.address.val)
    (poolGap : rx.address.val+rx.fileSize.val+poolSize ≤ rw.address.val-backing ∨
      rw.address.val-backing+width ≤ rx.address.val+rx.fileSize.val)
    (positive : 0 < width) (covered : width ≤ rw.fileSize.val+backing) :
    mapped (segments qs) (rw.address.val-backing) width = .ok (rw.offset.val-backing) := by
  have rwMem := GapSourceGeometry.selected_mem
    (test := fun p => p.kind.val == 1 && p.flags.val == 6) selected
  have rwAt := List.mk_mem_zipIdx_iff_getElem?.mp rwMem.1
  have pairwise : List.Forall₂ (fun item q =>
      candidate (rw.address.val-backing) width q = (item.1.kind.val == 1 && item.1.flags.val == 6) ∧
      ((item.1.kind.val == 1 && item.1.flags.val == 6) = true →
        q.offset.val+(rw.address.val-backing-q.address.val) = rw.offset.val-backing)) ps.zipIdx qs := by
    apply List.forall₂_iff_get.mpr
    refine ⟨shape.length_eq, ?_⟩
    intro j hj hk
    have member := List.getElem_mem hj
    have given := (List.forall₂_iff_get.mp shape).2 j hj hk
    simp only [List.get_eq_getElem] at given ⊢
    generalize itemEq : ps.zipIdx[j] = item at member given ⊢
    rcases item with ⟨p,i⟩
    generalize qEq : qs[j] = q at given ⊢
    simp only [LoadShape] at given
    obtain ⟨kind,fields⟩ := given
    have sameAt (j : Nat) (r : Program) (slot : ps[j]? = some r) (eq : i = j) : p = r := by
      have seen := List.mk_mem_zipIdx_iff_getElem?.mp member
      rw [eq,slot] at seen
      exact Option.some.inj seen.symm
    by_cases hit : i = wi
    · have eq := sameAt wi rw rwAt hit
      subst p
      have kinds : rw.kind.val = 1 ∧ rw.flags.val = 6 := by simpa only [Bool.and_eq_true,beq_iff_eq] using rwMem.2
      have load := kinds.1
      have flag := kinds.2
      obtain ⟨addr,off,size⟩ := fields load
      simp only [hit,↓reduceIte] at addr off size
      simp [candidate,kind,load,flag,addr,off,size,covered]
    have notRW : p ≠ rw := by
      intro eq
      subst p
      have accepted : (rw,i) ∈ ps.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) :=
        List.mem_filter.mpr ⟨member,rwMem.2⟩
      rw [selected] at accepted
      exact hit (congrArg Prod.snd (List.mem_singleton.mp accepted))
    have rejected : (p.kind.val == 1 && p.flags.val == 6) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have accepted : (p,i) ∈ ps.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) := List.mem_filter.mpr ⟨member,yes⟩
      rw [selected] at accepted
      exact hit (congrArg Prod.snd (List.mem_singleton.mp accepted))
    rw [rejected]
    refine ⟨?_,by simp⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    have facts : q.kind.val = 1 ∧ q.address.val ≤ rw.address.val-backing ∧
        rw.address.val-backing+width ≤ q.address.val+q.fileSize.val := by
      simpa [candidate,and_assoc] using yes
    have load : p.kind.val = 1 := by simpa [kind] using facts.1
    obtain ⟨addr,off,size⟩ := fields load
    simp only [hit,↓reduceIte] at addr off size
    have oldSize := sizes p (List.fst_mem_of_mem_zipIdx member) load
    by_cases rxHit : i = ri
    · have eq := sameAt ri rx rxAt rxHit
      subst p
      simp only [rxHit,↓reduceIte] at size
      have apart : rx.fileSize.val = 0 ∨ rx.address.val+rx.memorySize.val ≤ rw.address.val-backing ∨
          rw.address.val-backing+width ≤ rx.address.val := by
        by_cases empty : rx.fileSize.val = 0
        · exact Or.inl empty
        · exact Or.inr (gap rx (List.fst_mem_of_mem_zipIdx member) load notRW (by omega))
      omega
    · simp only [rxHit,↓reduceIte] at size
      by_cases empty : p.fileSize.val = 0
      · omega
      have apart := gap p (List.fst_mem_of_mem_zipIdx member) load notRW (by omega)
      omega
  rw [mapped_offsets]
  have eq := offsets_transport pairwise
  rw [eq]
  simp [selected,uniqueOffset]
end ElfDenotation.GapLoadGeometry
