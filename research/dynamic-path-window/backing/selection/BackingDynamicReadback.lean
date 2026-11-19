import BackingMapping
import DynamicPrefixTransport

namespace ElfDenotation.BackingMapping
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore
open LocalRoles RoleCore UsefulConstruction IsolatedLoad SharedLoadGeometry

/-- Actual runtime DYNAMIC selection/mapping after source-grounded backing relocation. -/
theorem readDynamic_programs (before : DirectBoundary.Boundary source) (target : Buffer)
    (w : Program) (member : w ∈ before.image.programs) (load : w.kind.val = 1)
    (starts : w.offset.val ≤ before.image.layout.program.offset.val)
    (covered : before.image.layout.program.offset.val+before.image.layout.program.fileSize.val ≤
      w.offset.val+w.fileSize.val)
    (virtualStart : w.address.val ≤ before.image.layout.program.address.val)
    (coordinate : before.image.layout.program.offset.val-w.offset.val =
      before.image.layout.program.address.val-w.address.val)
    (grows : source.size ≤ target.size) (backed : sink+w.fileSize.val ≤ target.size)
    (sinkFits : sink < 256^8)
    (destFits : sink+(before.image.layout.program.offset.val-w.offset.val) < 256^8)
    (walked : dynamicPrefix target before.image.order
      (sink+(before.image.layout.program.offset.val-w.offset.val))
      (before.image.layout.program.fileSize.val/16) = .ok before.image.dynamic.rows.tail) :
    readDynamic target before.image.order (programs before.image.programs w sink) =
      .ok before.image.dynamic.rows.tail := by
  have sourceCheck : before.image.programs.all (fun row => row.kind.val != 1 ||
      (row.fileSize.val ≤ row.memorySize.val && row.offset.val+row.fileSize.val ≤ source.size &&
        row.address.val+row.memorySize.val ≤ 2^64)) = true := by
    have observed := (source_row_stages before).2.1
    by_contra different
    have no : before.image.programs.all (fun row => row.kind.val != 1 ||
        (row.fileSize.val ≤ row.memorySize.val && row.offset.val+row.fileSize.val ≤ source.size &&
          row.address.val+row.memorySize.val ≤ 2^64)) = false := Bool.eq_false_iff.mpr different
    unfold readDynamic at observed
    rw [no] at observed
    simp [ElfDenotation.require,Bind.bind,Except.bind] at observed
  let move := fun row : Program => match movedProgramOffset w row sink with
    | none => row
    | some dest => {row with offset := ⟨dest % (256^8),Nat.mod_lt _ (by decide)⟩}
  have targetCheck : (programs before.image.programs w sink).all (fun row => row.kind.val != 1 ||
      (row.fileSize.val ≤ row.memorySize.val && row.offset.val+row.fileSize.val ≤ target.size &&
        row.address.val+row.memorySize.val ≤ 2^64)) = true := by
    apply List.all_eq_true.mpr
    intro fresh found
    obtain ⟨row,old,rfl⟩ := List.mem_map.mp found
    have valid := List.all_eq_true.mp sourceCheck row old
    by_cases isLoad : row.kind.val = 1
    · simp only [isLoad,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at valid
      change (move row).kind.val != 1 || _ = true
      cases moved : movedProgramOffset w row sink with
      | none => simp [move,moved,isLoad,valid.1.1,valid.2,
          show row.offset.val+row.fileSize.val ≤ target.size by omega]
      | some dest =>
        have geometry := moved
        unfold movedProgramOffset at geometry
        split at geometry
        next condition =>
          simp only [Option.some.injEq] at geometry
          have contain := condition
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at contain
          have modBound := Nat.mod_le dest (256^8)
          have fit : dest % (256^8)+row.fileSize.val ≤ target.size := by omega
          simp [move,moved,isLoad,valid.1.1,valid.2,fit]
        next condition => contradiction
    · change (move row).kind.val != 1 || _ = true
      cases moved : movedProgramOffset w row sink <;> simp [move,moved,isLoad]
  let dyn := before.image.layout.program
  let dest := sink+(dyn.offset.val-w.offset.val)
  have dynMoved : movedProgramOffset w dyn sink = some dest := by
    simp [movedProgramOffset,dyn,dest,starts,covered,virtualStart,coordinate]
  have selection : (programs before.image.programs w sink).filter (fun row => row.kind.val == 2) =
      [{dyn with offset := ⟨dest, destFits⟩}] := by
    have invariant (row : Program) : ((move row).kind.val == 2) = (row.kind.val == 2) := by
      dsimp [move]; cases movedProgramOffset w row sink <;> rfl
    change (before.image.programs.map move).filter _ = _
    rw [List.filter_map]
    simp only [Function.comp_def,invariant]
    rw [before.image.layout.programSelected]
    change [move dyn] = _
    simp only [move,dynMoved]
    congr 2
    apply Fin.ext
    exact Nat.mod_eq_of_lt destFits
  obtain ⟨extent,sourceMapped,offset,_,memory⟩ := source_dynamic_extent before
  have fields := mapExtent_fields sourceMapped
  have mapping := mapped_programs before.image.programs w sink member load virtualStart
    (show dyn.address.val+dyn.fileSize.val ≤ w.address.val+w.fileSize.val by dsimp [dyn]; omega)
    (by simpa [fields.1,fields.2] using extent.mapping) sinkFits
  have targetMapping : ElfDenotation.mapped
      (segments (programs before.image.programs w sink)) dyn.address.val dyn.fileSize.val = .ok dest := by
    simpa only [dest,dyn,← coordinate] using mapping
  have fits : dest+dyn.fileSize.val ≤ target.size := by dsimp [dest,dyn]; omega
  have noWrap : dyn.address.val+dyn.fileSize.val ≤ 2^64 := by
    simpa [fields.1,fields.2] using extent.noWrap
  let movedExtent : Extent target (programs before.image.programs w sink) :=
    ⟨dyn.address.val,dest,dyn.fileSize.val,noWrap,targetMapping,fits⟩
  have attach_ok {α : Type} {x : Except String α} {value : α} (h : x = .ok value) :
      MonadAttach.attach x = .ok ⟨value,h⟩ := by subst x; rfl
  have attached := attach_ok targetMapping
  have mappedTarget : mapExtent target (programs before.image.programs w sink)
      dyn.address.val dyn.fileSize.val = .ok movedExtent := by
    unfold mapExtent
    rw [dite_eq_left noWrap,attached]
    simp only [Bind.bind,Except.bind]
    rw [dite_eq_left fits]
    rfl
  unfold readDynamic
  rw [targetCheck,selection]
  simp only [ElfDenotation.require,↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind]
  have memory' : dyn.fileSize.val ≤ dyn.memorySize.val := memory
  simp only [memory',decide_true,↓reduceIte]
  rw [mappedTarget]
  simpa only [movedExtent,dyn,dest,beq_self_eq_true,↓reduceIte,Pure.pure,Except.pure,
    Bind.bind,Except.bind,show rowSize (dynamic .elf64) = 16 from rfl] using walked

end ElfDenotation.BackingMapping
