import DemandReadback
namespace ElfDenotation.RetainedTextPlacement
open Growth DirectBoundary NameOnly.RuntimeCore SharedLoadGeometry IsolatedLoad
open ScheduleAudit ScalarDescriptionProbe NoteSwapRemoval LocalRoles

theorem candidate_observed (selected : Nat × Nat) (found : candidate source before rw sink budget = .ok selected) :
    source.size ≤ sink ∧ sink+rw.fileSize.val ≤ budget ∧
      mapped (segments (BackingMapping.programs before.image.programs rw sink))
        before.image.dynamic.pool.address before.image.dynamic.pool.size = .ok before.image.dynamic.pool.offset ∧
      ∃ good : GoodOffsets source.size (offsetFields before.image rw sink),
        ∃ choice : ByteDemandChoice.Candidate before.image.programs.length,
          selected = pair before.image.header.phoff.val choice ∧
          ByteDemandChoice.accepts before.image.header.phoff.val
            (updatedByte source before.image.order (offsetUpdates _ good))
            (significant before.image) (demands before) choice = true := by
  by_cases physical : source.size ≤ sink ∧ sink+rw.fileSize.val ≤ budget
  · have budgetOk : (decide (source.size ≤ sink) && decide (sink+rw.fileSize.val ≤ budget)) = true := by simp [physical]
    unfold candidate at found
    simp only [require,budgetOk,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure] at found
    cases mappedEq : mapped (segments (BackingMapping.programs before.image.programs rw sink))
        before.image.dynamic.pool.address before.image.dynamic.pool.size with
    | error e => simp [mappedEq] at found
    | ok off =>
      rw [mappedEq] at found
      dsimp only at found
      by_cases stationary : off = before.image.dynamic.pool.offset
      · simp only [stationary,beq_self_eq_true,↓reduceIte] at found
        split at found
        next good =>
          cases selection : selectTextOrder source before (offsetUpdates _ good) with
          | error e => simp [selection] at found
          | ok choice =>
            simp only [selection] at found
            cases found
            exact ⟨physical.1,physical.2,by rw [stationary],good,choice.property⟩
        next => contradiction
      · simp [stationary] at found
  · simp [candidate,require,Bool.and_eq_true,physical,Bind.bind,Except.bind] at found

theorem candidate_complete (before : Boundary source) (rw : Program)
    (stride : before.image.header.phentsize.val = 56)
    (count : before.image.header.phnum.val = before.image.programs.length)
    (rowsFit : before.image.header.phoff.val+56*before.image.programs.length ≤ source.size)
    (placed : source.size ≤ sink) (budgeted : sink+rw.fileSize.val ≤ budget)
    (stationary : mapped (segments (BackingMapping.programs before.image.programs rw sink))
      before.image.dynamic.pool.address before.image.dynamic.pool.size = .ok before.image.dynamic.pool.offset)
    (good : GoodOffsets source.size (offsetFields before.image rw sink))
    (available : ∃ choice : ByteDemandChoice.Candidate before.image.programs.length,
      ByteDemandChoice.accepts before.image.header.phoff.val
        (updatedByte source before.image.order (offsetUpdates _ good))
        (significant before.image) (demands before) choice = true) :
    ∃ selected, candidate source before rw sink budget = .ok selected := by
  obtain ⟨choice,found⟩ := ByteDemandChoice.select_complete available
  let selected := pair before.image.header.phoff.val choice.val
  have selection : selectTextOrder source before (offsetUpdates _ good) =
      .ok ⟨selected,choice.val,rfl,choice.property⟩ := by
    simp [selectTextOrder,require,stride,count,rowsFit,found,selected,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨selected,by simp [candidate,require,placed,budgeted,stationary,good,selection,
    Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem construct_witness (before : Boundary source) (rw : Program) (page budget start : Nat)
    (start_eq : start = CongruentPlacement.afterHeaderPage source.size rw.address.val rw.alignment.val before.image.header.phoff.val page)
    (unique : before.image.programs.filter (fun p => p.kind.val == 1 && p.flags.val == 6) = [rw])
    (shape : (before.image.header.kind.val == 3 && before.image.header.machine.val == 183 &&
      before.image.header.phentsize.val == 56 && before.image.header.shentsize.val == 64 &&
      !(before.image.programs.any fun p => p.kind.val == 6) && rw.alignment.val > 0 &&
      page > 0 && rw.alignment.val % page == 0 &&
      rw.offset.val % rw.alignment.val == rw.address.val % rw.alignment.val) = true)
    (phCount : before.image.header.phnum.val = before.image.programs.length)
    (phBound : before.image.header.phoff.val+56*before.image.programs.length ≤ source.size)
    (tags : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true)
    (tight : FixedRootRemoval.tightExtent before.image.dynamic.rows.length
      before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true)
    (shiftFits : before.image.layout.program.offset.val+
      (before.image.layout.program.fileSize.val-16) ≤ source.size)
    (bodyFits : rw.offset.val+rw.fileSize.val ≤ source.size)
    (initialBudget : CongruentPlacement.afterHeaderPage source.size rw.address.val rw.alignment.val
      before.image.header.phoff.val page+rw.fileSize.val ≤ budget)
    (available : ∃ k < (budget-(start+rw.fileSize.val))/rw.alignment.val+1,
        ∃ good : GoodOffsets source.size (offsetFields before.image rw (start+k*rw.alignment.val)),
          source.size ≤ (start+k*rw.alignment.val) ∧ (start+k*rw.alignment.val)+rw.fileSize.val ≤ budget ∧
          mapped (segments (BackingMapping.programs before.image.programs rw (start+k*rw.alignment.val)))
            before.image.dynamic.pool.address before.image.dynamic.pool.size = .ok before.image.dynamic.pool.offset ∧
          ∃ choice : ByteDemandChoice.Candidate before.image.programs.length,
            ByteDemandChoice.accepts before.image.header.phoff.val
              (updatedByte source before.image.order (offsetUpdates _ good))
              (significant before.image) (demands before) choice = true) :
    ∃ sink, ∃ (selected : Nat × Nat), ∃ (prepared : {target : Buffer // target.size ≤ budget}),
      (∃ k < (budget-(start+rw.fileSize.val))/rw.alignment.val+1, sink = start+k*rw.alignment.val) ∧
      candidate source before rw sink budget = .ok selected ∧
      PreparedRemoval.prepare source before rw sink budget = .ok prepared ∧
      construct source before page budget = .ok (exchange prepared.val selected.1 selected.2) ∧
      ∀ entry ∈ before.image.dynamic.entries.tail, ∀ text, entry.text = some text →
        RoleCore.readText (exchange prepared.val selected.1 selected.2)
          before.image.dynamic.pool.offset before.image.dynamic.pool.size entry.row.2.1.val = .ok text := by
  let count := (budget-(start+rw.fileSize.val))/rw.alignment.val+1
  let test := fun sink => (candidate source before rw sink budget).toOption
  have stride : before.image.header.phentsize.val = 56 := by
    have facts := shape
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at facts
    aesop
  obtain ⟨sink,selected,searched,chosen,grid⟩ := firstFeasible_complete test rw.alignment.val count start (by
    obtain ⟨k,bound,good,placed,budgeted,stationary,order⟩ := available
    obtain ⟨selected,found⟩ := candidate_complete before rw stride phCount phBound placed budgeted stationary good order
    exact ⟨k,bound,by simp [test,found,Except.toOption]⟩)
  have found : candidate source before rw sink budget = .ok selected := by
    cases h : candidate source before rw sink budget <;> simp_all [test,Except.toOption]
  obtain ⟨a,b⟩ := selected
  obtain ⟨placed,budgeted,stationary,good,choice,selectedEq,accepted⟩ := candidate_observed (a,b) found
  have startBudget : start+rw.fileSize.val ≤ budget := by simpa only [start_eq] using initialBudget
  simp only [count,test] at searched
  obtain ⟨edited,edit,size⟩ := FixedRootRemoval.success source before tags tight shiftFits
  obtain ⟨plan,made⟩ := makePlacement_succeeds (size ▸ bodyFits) placed budgeted good
  have updates : plan.updates = offsetUpdates _ good := by
    unfold makePlacement at made
    repeat' first | split at made | cases made
    rfl
  have prepared : PreparedRemoval.prepare source before rw sink budget =
      .ok ⟨emit before.image.order plan,within_budget plan⟩ := by
    simp [PreparedRemoval.prepare,edit,made,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine ⟨sink,(a,b),⟨emit before.image.order plan,within_budget plan⟩,grid,found,prepared,?_,?_⟩
  · simp only [construct,unique,shape,require,↓reduceIte,← start_eq,startBudget,decide_true,
      searched,prepared,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · intro entry member text named
    have ax := congrArg Prod.fst selectedEq
    have bx := congrArg Prod.snd selectedEq
    simpa only [← ax,← bx] using emitted_text before plan choice phBound
      (by simpa only [updates] using accepted) entry member text named
end ElfDenotation.RetainedTextPlacement
