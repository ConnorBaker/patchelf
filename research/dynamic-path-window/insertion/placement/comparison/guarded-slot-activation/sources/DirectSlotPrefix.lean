import DirectSlotWire
namespace ElfDenotation.DirectSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction StrippedRemoval TrailingReactivation RequestedEffects

/-- One append law applies to each finite declared view of the same DYNAMIC start.
Both first-NULL walks are actual executable reads of the output. -/
theorem appendedPrefix (before : DirectBoundary.Boundary src) (mode : PathMode)
    (g : Available before text first next got) (fuel : Nat)
    (enough : before.image.dynamic.rows.length+1 < fuel)
    (fit : position before before.image.dynamic.rows.length+16 ≤ src.size) :
    let base := before.image.layout.program.offset.val
    let off := position before before.image.dynamic.rows.length
    let dst := fill src before.image.order off (row mode first) fit
    dynamicPrefix dst before.image.order base fuel = .ok (before.image.dynamic.rows ++ [row mode first]) := by
  intro base off dst
  obtain ⟨_,oldWalk⟩ := source_dynamic_prefix before
  have grow : src.size ≤ dst.size := by simp [dst,fill,ScheduleMaterialization.eagerBuffer_eq]
  have replay (atPos : Nat) (value : NameOnly.RuntimeCore.Dynamic)
      (read : ((Schema.readRow before.image.order (dynamic .elf64) atPos).run src).value=.ok value)
      (clear : atPos+16 ≤ off ∨ off+8 ≤ atPos) :
      ((Schema.readRow before.image.order (dynamic .elf64) atPos).run dst).value=.ok value := by
    have eq := (Schema.readRow before.image.order (dynamic .elf64) atPos).replay src dst value read grow (by
      intro i hi
      have loc := Schema.readRow_support before.image.order (dynamic .elf64) atPos src i hi
      change atPos ≤ i ∧ i < atPos+16 at loc
      symm
      apply fill_frame g.slot mode fit
      change i < off ∨ off+8 ≤ i
      omega)
    exact (congrArg Outcome.value eq).trans read
  refine dynamicPrefix_of_rows _ ?_ (by simpa using enough) ?_ next g.zeros.2 ?_
  · intro r member
    rw [List.mem_append,List.mem_singleton] at member
    rcases member with old|rfl
    · exact dynamicPrefix_nonzero oldWalk _ old
    · cases mode <;> simp [row,PathMode.tag]
  · intro i
    by_cases old : i.val < before.image.dynamic.rows.length
    · have seen := dynamicPrefix_row oldWalk i.val old
      rw [List.getElem_append_left old]
      apply replay _ _ seen (Or.inl ?_)
      change base + i.val * 16 + 16 ≤ base + before.image.dynamic.rows.length * 16
      omega
    · have bound := i.isLt
      simp only [List.length_append,List.length_singleton] at bound
      have last : i.val=before.image.dynamic.rows.length := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [last,Nat.sub_self,List.getElem_singleton]
      exact read_fill fit
  · have endPos : base+(before.image.dynamic.rows ++ [row mode first]).length*16=off+16 := by
      simp [base,off,position,Nat.add_mul,Nat.add_assoc]
    rw [endPos]
    exact replay _ _ g.following (Or.inr (by omega))

end ElfDenotation.DirectSlot
