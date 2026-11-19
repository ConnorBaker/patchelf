import GeneralRetainedSuccess
import PreparedAssociation
import OrderedDynamicDecode
namespace ElfDenotation.RetainedTextPlacement
open Growth Growth.FormatSpec DirectBoundary NameOnly.RuntimeCore SharedLoadGeometry IsolatedLoad
open ScheduleAudit ScalarDescriptionProbe NoteSwapRemoval LocalRoles PreparedRemoval SectionVersions

theorem construct_joint (before : Boundary source) (rw : Program) (page budget start : Nat)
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
              (significant before.image) (demands before) choice = true)
    (admitted : ∀ k < (budget-(start+rw.fileSize.val))/rw.alignment.val+1, ∀ selected,
      candidate source before rw (start+k*rw.alignment.val) budget = .ok selected →
      AssociatedProfile source before rw (start+k*rw.alignment.val) budget) :
    ∃ target dyn pool programs, construct source before page budget = .ok target ∧ target.size ≤ budget ∧
      runtimePool target = .ok before.image.dynamic.pool ∧
      readAssociation target = .ok (dyn,pool) ∧ dyn.index = before.image.layout.binding.index ∧
      field dyn.row .link = pool.index ∧
      pool.index = field before.image.layout.sectionRow .link ∧
      field pool.row .address = before.image.dynamic.pool.address ∧
      field pool.row .offset = before.image.dynamic.pool.offset ∧
      field pool.row .fileSize = before.image.dynamic.pool.size ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok programs ∧
      SharedDynamicFormat.decode SharedDocument.dynamicOwners target before.image.order programs =
        .ok ⟨before.image.dynamic.rows.tail,before.image.dynamic.pool,before.image.dynamic.entries.tail⟩ ∧
      ∀ entry ∈ before.image.dynamic.entries.tail, ∀ text, entry.text = some text →
        RoleCore.readText target before.image.dynamic.pool.offset before.image.dynamic.pool.size
          entry.row.2.1.val = .ok text := by
  obtain ⟨sink,selected,prepared,grid,accepted,made,constructed,texts⟩ :=
    construct_witness before rw page budget start start_eq unique shape phCount phBound
      tags tight shiftFits bodyFits initialBudget available
  obtain ⟨k,inGrid,rfl⟩ := grid
  let profile := admitted k inGrid selected accepted
  obtain ⟨placed,budgeted,stationary,good,choice,selectedEq,acceptedBytes⟩ := candidate_observed selected accepted
  have endpoint := accepted_endpoints before (offsetUpdates _ good) choice phBound acceptedBytes
  have slots : selected.1 = selected.2 ∨
      ∃ i j, i < before.image.programs.length ∧ j < before.image.programs.length ∧
        selected.1 = before.image.header.phoff.val+56*i ∧
        selected.2 = before.image.header.phoff.val+56*j := by
    rw [selectedEq]
    cases choice with
    | none => exact Or.inl rfl
    | some indices => exact Or.inr ⟨indices.1.val,indices.2.val,indices.1.isLt,indices.2.isLt,rfl,rfl⟩
  have endpoint' : StationaryPoolChoice.compatible source before.image.order (offsetUpdates _ profile.good)
      before.image.dynamic.pool.offset before.image.dynamic.pool.size selected.1 selected.2 = true := by
    simpa only [selectedEq] using endpoint
  have bounds : selected.1 = selected.2 ∨
      (before.image.header.phoff.val ≤ selected.1 ∧
       selected.1+56 ≤ before.image.header.phoff.val+56*before.image.programs.length ∧
       before.image.header.phoff.val ≤ selected.2 ∧
       selected.2+56 ≤ before.image.header.phoff.val+56*before.image.programs.length) := by
    rcases slots with identity | ⟨i,j,hi,hj,first,last⟩
    · exact Or.inl identity
    · right; omega
  obtain ⟨other,dyn,pool,otherMade,runtime,association,di,dl,pi,pa,po,ps,head,
      programs,programRead,dynamicRead,poolRead⟩ :=
    realizes_association_and_runtime profile stationary slots bounds endpoint'
  have equal : other = prepared := Except.ok.inj (otherMade.symm.trans made)
  subst other
  exact ⟨_,dyn,pool,programs,constructed,prepared.property,runtime,association,
    di,dl,pi,pa,po,ps,head,programRead,
    OrderedDynamicDecode.decode_tail before _ programs _ dynamicRead poolRead texts,texts⟩
end ElfDenotation.RetainedTextPlacement
