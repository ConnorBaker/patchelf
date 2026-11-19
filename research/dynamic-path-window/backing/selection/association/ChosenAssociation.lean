import StationaryPoolChoiceSuccess
import PreparedAssociation

namespace ElfDenotation.StationaryPoolChoice
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore DirectBoundary IsolatedLoad SectionVersions PreparedRemoval

/-- Source geometry, a stationary mapped pool, and one feasible order suffice for
the public caller's actual candidate construction and its section association. -/
theorem construct_association (src : Buffer) (before : Boundary src) (page budget : Nat) (rw : Program)
    (sinkEq : sink = CongruentPlacement.afterHeaderPage src.size rw.address.val rw.alignment.val before.image.header.phoff.val page)
    (p : AssociatedProfile src before rw sink budget)
    (unique : before.image.programs.filter (fun r => r.kind.val == 1 && r.flags.val == 6) = [rw])
    (format : (before.image.header.kind.val == 3 && before.image.header.machine.val == 183 &&
      before.image.header.phentsize.val == 56 && before.image.header.shentsize.val == 64 &&
      !(before.image.programs.any fun r => r.kind.val == 6) && rw.alignment.val > 0 &&
      page > 0 && rw.alignment.val % page == 0 &&
      rw.offset.val % rw.alignment.val == rw.address.val % rw.alignment.val) = true)
    (stationary : mapped (segments (BackingMapping.programs before.image.programs rw sink))
      before.image.dynamic.pool.address before.image.dynamic.pool.size = .ok before.image.dynamic.pool.offset)
    (available : ∃ pair, AllowedOrder before.image src.size pair ∧ EndpointValues src before.image.order
      (offsetUpdates _ p.good) before.image.dynamic.pool.offset before.image.dynamic.pool.size pair.1 pair.2) :
    ∃ out dyn pool, construct src before page budget = .ok out ∧ out.size ≤ budget ∧
      runtimePool out = .ok before.image.dynamic.pool ∧
      readAssociation out = .ok (dyn,pool) ∧ dyn.index = before.image.layout.binding.index ∧
      field dyn.row .link = pool.index ∧ pool.index = field before.image.layout.sectionRow .link ∧
      field pool.row .address = before.image.dynamic.pool.address ∧
      field pool.row .offset = before.image.dynamic.pool.offset ∧ field pool.row .fileSize = before.image.dynamic.pool.size ∧
      runtimeHeader out = .ok (before.image.order,before.image.header) ∧
      ∃ programs, readPrograms out before.image.order before.image.header = .ok programs ∧
        readDynamic out before.image.order programs = .ok before.image.dynamic.rows.tail ∧
        SharedDynamicFormat.decodePool SharedDocument.dynamicOwners out programs before.image.dynamic.rows.tail =
          .ok before.image.dynamic.pool := by
  subst sink
  obtain ⟨pair,chosen,allowed,agree⟩ := choose_complete src before page rw unique stationary p.good available
  have bounds := allowedOrder_bounds allowed
  have slots : pair.1 = pair.2 ∨ ∃ i j, i < before.image.programs.length ∧ j < before.image.programs.length ∧
      pair.1 = before.image.header.phoff.val+56*i ∧ pair.2 = before.image.header.phoff.val+56*j := by
    rcases allowed with fixed | ⟨noteRow,note,row,i,noteOnly,_,_,_,member,_,rfl⟩
    · rw [fixed]; exact Or.inl rfl
    · have noteSel : (noteRow,note) ∈ before.image.programs.zipIdx.filter (fun (q,_) => q.kind.val == 4) := by
        rw [noteOnly]; simp
      have hi := List.mem_zipIdx' member
      have hj := List.mem_zipIdx' (List.mem_of_mem_filter noteSel)
      exact Or.inr ⟨i,note,by omega,by omega,rfl,rfl⟩
  obtain ⟨target,dyn,pool,prepared,runtime,association⟩ := realizes_association_and_runtime p stationary slots (a := pair.1) (b := pair.2) (by
    rcases bounds with fixed | ⟨a,b,c,d,_⟩
    · left; rw [fixed]
    · exact Or.inr ⟨a,b,c,d⟩) agree
  have sep : ScopedBackingRemoval.separate before page budget true = .ok target := by
    simp at format
    have noPhdr := format.1.1.1.1.2
    simp [ScopedBackingRemoval.separate, unique, format, p.affordable, prepared, require,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [ite_eq_left noPhdr]
  exact ⟨NoteSwapRemoval.exchange target.val pair.1 pair.2,dyn,pool,by simp [construct,chosen,sep,Bind.bind,Except.bind,Pure.pure,Except.pure],
    target.property,runtime,association⟩
end ElfDenotation.StationaryPoolChoice
