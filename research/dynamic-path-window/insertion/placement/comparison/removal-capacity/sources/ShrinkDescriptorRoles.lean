import ShrinkTables
import ShrinkLoadFrame
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec LocalRoles RoleCore SectionVersions NameOnly.RuntimeCore SharedDocument GapInsertion

theorem RootRows.all_valid {ps qs : List Program} (rel : RootRows ps qs) (size : Nat) :
    qs.all (fun r => r.kind.val != 1 || (r.fileSize.val ≤ r.memorySize.val && r.offset.val+r.fileSize.val ≤ size &&
      r.address.val+r.memorySize.val ≤ 2^64)) =
    ps.all (fun r => r.kind.val != 1 || (r.fileSize.val ≤ r.memorySize.val && r.offset.val+r.fileSize.val ≤ size &&
      r.address.val+r.memorySize.val ≤ 2^64)) := by
  induction rel with
  | nil => rfl
  | cons step _ ih =>
    rcases step with rfl|⟨old,new⟩
    · simp only [List.all_cons,ih]
    · simp only [List.all_cons,ih,old,new]
      rfl

theorem program_update (before : DirectBoundary.Boundary src) (s : Source before idx) (n : Nat) :
    let ps := updateOne before.image.programs idx (resizeProgram · n)
    RootRows before.image.programs ps ∧ ps.filter (fun p => p.kind.val == 2) = [resizeProgram before.image.layout.program n] := by
  let xs := before.image.programs
  let root := before.image.layout.program
  let f := fun (p : Program) => if p.kind.val = 2 then resizeProgram p n else p
  have selected := s.selected
  have good := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 2) selected
  have rootKind : root.kind.val = 2 := by simpa using good.2
  have eq : updateOne xs idx (resizeProgram · n) = xs.map f := by
    apply List.ext_getElem
    · simp [updateOne]
    · intro i hi hj
      have mem : i < xs.length := by simpa using hj
      have entry : (xs[i],i) ∈ xs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨mem,rfl⟩)
      have hit : (xs[i]).kind.val = 2 ↔ i=idx := by
        constructor
        · intro isDyn
          have found : (xs[i],i) ∈ xs.zipIdx.filter (fun e => e.1.kind.val == 2) := List.mem_filter.mpr ⟨entry,by simp [isDyn]⟩
          rw [show xs.zipIdx.filter (fun e => e.1.kind.val == 2) = [(root,idx)] from selected] at found
          exact congrArg Prod.snd (List.mem_singleton.mp found)
        · rintro rfl
          have rootAt := List.mk_mem_zipIdx_iff_getElem?.mp good.1
          obtain ⟨_,known⟩ := List.getElem?_eq_some_iff.mp rootAt
          exact (congrArg (fun p : Program => p.kind.val) known).trans rootKind
      simp [updateOne,f,hit]
  dsimp only
  rw [show updateOne before.image.programs idx (resizeProgram · n) = xs.map f from eq]
  constructor
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [xs],?_⟩
    intro i h k
    simp only [List.get_eq_getElem,List.getElem_map,f]
    split
    next hit => exact Or.inr ⟨hit,hit⟩
    next _ => exact Or.inl rfl
  · have stable (p : Program) : (f p).kind = p.kind := by unfold f; split <;> rfl
    rw [List.filter_map]
    change (xs.filter (fun p => (f p).kind.val == 2)).map f = _
    simp only [stable]
    rw [show xs.filter (fun p => p.kind.val == 2) = [root] from before.image.layout.programSelected]
    simp [f,rootKind]
    rfl
end ElfDenotation.SameRootShrink
