import SharedLoadGeometry
namespace ElfDenotation.ProjectedDynamicExtent
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry

/-- The actual mapper ignores flags, memory size, alignment and physical address. -/
theorem mapped_projection (same : List.Forall₂ (fun (p q : Program) =>
    p.kind = q.kind ∧ p.address = q.address ∧ p.fileSize = q.fileSize ∧ p.offset = q.offset) ps qs) :
    mapped (segments ps) address width = mapped (segments qs) address width := by
  rw [mapped_offsets,mapped_offsets]
  apply congrArg uniqueOffset
  induction same with
  | nil => rfl
  | @cons p q ps qs head tail ih =>
    rcases head with ⟨kind,addr,size,off⟩
    have sameCandidate : candidate address width p = candidate address width q := by
      simp only [candidate,kind,addr,size]
    simp only [mappingOffsets,List.filter_cons,sameCandidate]
    split
    · simp only [List.map_cons,off,addr]
      exact congrArg (fun xs => (q.offset.val+(address-q.address.val)) :: xs) ih
    · exact ih


/-- A local consumer law, not a source qualifier: the four elected row equations
and foreign LOAD noncontainment must be established from emitted-PHT correspondence. -/
theorem elected_extent (target : Buffer) (earlier later : List Program) (rw : Program)
    (kind : rw.kind.val = 1)
    (address : rw.address.val = oldAddress-backing)
    (offset : rw.offset.val = oldOffset-backing)
    (size : rw.fileSize.val = oldSize+backing)
    (covered : width ≤ oldSize+backing)
    (foreign : ∀ p ∈ earlier++later, p.kind.val = 1 →
      oldAddress-backing < p.address.val ∨
        p.address.val+p.fileSize.val < oldAddress-backing+width)
    (noWrap : oldAddress-backing+width ≤ 2^64)
    (fits : oldOffset-backing+width ≤ target.size) :
    ∃ extent : Extent target (earlier++rw::later),
      mapExtent target (earlier++rw::later) (oldAddress-backing) width = .ok extent ∧
      extent.offset = oldOffset-backing := by
  have excluded : (earlier++later).filter (candidate (oldAddress-backing) width) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p member hit
    have facts : p.kind.val = 1 ∧ p.address.val ≤ oldAddress-backing ∧
        oldAddress-backing+width ≤ p.address.val+p.fileSize.val := by
      simpa [candidate,Bool.and_eq_true,and_assoc] using hit
    have apart := foreign p member facts.1
    omega
  have empty := List.append_eq_nil_iff.mp (by simpa only [List.filter_append] using excluded)
  have elected : candidate (oldAddress-backing) width rw = true := by
    simp [candidate,kind,address,size,covered]
  have mapping : mapped (segments (earlier++rw::later)) (oldAddress-backing) width =
      .ok (oldOffset-backing) := by
    rw [mapped_offsets]
    simp [mappingOffsets,List.filter_append,empty.1,empty.2,elected,uniqueOffset,address,offset]
  let extent : Extent target (earlier++rw::later) :=
    ⟨oldAddress-backing,oldOffset-backing,width,noWrap,mapping,fits⟩
  exact ⟨extent,mapExtent_complete extent,rfl⟩

end ElfDenotation.ProjectedDynamicExtent
