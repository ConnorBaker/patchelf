import RetainedTextPlacement
import NeededSourceFacts
import PoolConstruction
import PoolPrefixTransport
import SourceAssociated
import StationaryPoolChoiceSuccess
namespace ElfDenotation.RetainedTextPlacement
open Growth DirectBoundary NameOnly.RuntimeCore IsolatedLoad ScheduleAudit ScalarDescriptionProbe
open LocalRoles LocalRoles.RoleCore LocalRoles.VersionNeed.Reconstruction
open RootDescriptionSignature.PoolConstruction NoteSwapRemoval

theorem readText_prefix (target : Buffer) (base size code : Nat) (text : Text)
    (fits : base+size ≤ target.size) (room : code+text.val.length < size)
    (bytes : ∀ j, (bound : j < (text.val++[0]).length) →
      target.byte (base+code+j) = (text.val++[0])[j]) :
    readText target base size code = .ok text := by
  let raw := List.ofFn (fun i : Fin size => target.byte (base+i.val))
  have prefixEq : (raw.drop code).take (text.val.length+1) = text.val++[0] := by
    apply List.ext_getElem
    · simp [raw]; omega
    · intro j left right
      have within : code+j < size := by simp only [List.length_append,List.length_singleton] at right; omega
      simpa [raw,Nat.add_assoc] using bytes j right
  suffices valid : SuffixAt raw code text by
    simpa only [raw,List.length_ofFn] using readText_of_suffix target base raw
      (by simpa [raw] using fits) (fun i => by simp [raw]) valid
  refine ⟨(raw.drop code).drop (text.val.length+1),?_⟩
  simpa only [prefixEq,List.append_assoc,List.singleton_append] using
    (List.take_append_drop (text.val.length+1) (raw.drop code)).symm

theorem pull_bounded (source : Buffer) (choice : ByteDemandChoice.Candidate count)
    (rowsFit : base+56*count ≤ source.size) (inside : pos < source.size) :
    ByteDemandChoice.pull base choice pos < source.size := by
  cases choice with
  | none => exact inside
  | some indices =>
    obtain ⟨a,b⟩ := indices
    have := a.isLt
    have := b.isLt
    simp only [ByteDemandChoice.pull,origin]
    split_ifs <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at * <;> omega

theorem pair_pull (choice : ByteDemandChoice.Candidate count) :
    origin (pair base choice).1 (pair base choice).2 pos = ByteDemandChoice.pull base choice pos := by
  cases choice with
  | none => simp [pair,ByteDemandChoice.pull,origin]
  | some indices => cases indices; rfl

theorem emitted_demand (before : Boundary source) (p : Placement source edited budget)
    (choice : ByteDemandChoice.Candidate before.image.programs.length)
    (rowsFit : before.image.header.phoff.val+56*before.image.programs.length ≤ source.size)
    (accepted : ByteDemandChoice.accepts before.image.header.phoff.val
      (updatedByte source before.image.order p.updates) (significant before.image) (demands before) choice = true)
    (d : ByteDemandChoice.Demand) (member : d ∈ demands before) (inside : d.1 < source.size) :
    (exchange (emit before.image.order p) (pair before.image.header.phoff.val choice).1
      (pair before.image.header.phoff.val choice).2).byte d.1 = d.2 := by
  have kept := (ByteDemandChoice.accepted_meaning choice accepted).2 d member
  have bounded := pull_bounded source choice rowsFit inside
  have sourceEq : (emit before.image.order p).byte
      (origin (pair before.image.header.phoff.val choice).1 (pair before.image.header.phoff.val choice).2 d.1) = d.2 := by
    rw [pair_pull,prefix_byte p _ bounded]
    simpa only [updatedByte,bounded,↓reduceDIte] using kept
  have targetBound : d.1 < (emit before.image.order p).size := by
    change d.1 < p.sink+p.width
    have := p.placed
    omega
  simpa only [exchange,Buffer.byte,targetBound,↓reduceDIte] using sourceEq

theorem accepted_endpoints (before : Boundary source) (updates : List (OffsetUpdate source.size))
    (choice : ByteDemandChoice.Candidate before.image.programs.length)
    (rowsFit : before.image.header.phoff.val+56*before.image.programs.length ≤ source.size)
    (accepted : ByteDemandChoice.accepts before.image.header.phoff.val
      (updatedByte source before.image.order updates) (significant before.image) (demands before) choice = true) :
    StationaryPoolChoice.compatible source before.image.order updates before.image.dynamic.pool.offset
      before.image.dynamic.pool.size (pair before.image.header.phoff.val choice).1
      (pair before.image.header.phoff.val choice).2 = true := by
  obtain ⟨dynamic,pool,idx,row,resolved,unique,dynRow,dynKind,poolRow,link,kind,address,
    off,size,positive,fit,_⟩ := UsefulConstruction.source_associated_facts before
  rw [off,size] at fit
  rw [size] at positive
  have firstBound := pull_bounded source choice rowsFit (show before.image.dynamic.pool.offset < source.size by omega)
  have lastBound := pull_bounded source choice rowsFit
    (show before.image.dynamic.pool.offset+before.image.dynamic.pool.size-1 < source.size by omega)
  have values := (ByteDemandChoice.accepted_meaning choice accepted).2
  have first := values (before.image.dynamic.pool.offset,0) (by simp [demands])
  have last := values (before.image.dynamic.pool.offset+before.image.dynamic.pool.size-1,0) (by simp [demands])
  apply StationaryPoolChoice.compatible_iff_values.mpr
  refine ⟨⟨positive,fit,by simpa only [pair_pull] using firstBound,
    by simpa only [pair_pull] using lastBound⟩,?_,?_⟩
  · simpa only [updatedByte,firstBound,↓reduceDIte,pair_pull] using first
  · simpa only [updatedByte,lastBound,↓reduceDIte,pair_pull] using last


theorem emitted_text (before : Boundary source) (p : Placement source edited budget)
    (choice : ByteDemandChoice.Candidate before.image.programs.length)
    (rowsFit : before.image.header.phoff.val+56*before.image.programs.length ≤ source.size)
    (accepted : ByteDemandChoice.accepts before.image.header.phoff.val
      (updatedByte source before.image.order p.updates) (significant before.image) (demands before) choice = true)
    (entry : Entry) (member : entry ∈ before.image.dynamic.entries.tail)
    (text : Text) (named : entry.text = some text) :
    readText (exchange (emit before.image.order p) (pair before.image.header.phoff.val choice).1
      (pair before.image.header.phoff.val choice).2)
      before.image.dynamic.pool.offset before.image.dynamic.pool.size entry.row.2.1.val = .ok text := by
  have observed := (NeededSourceFacts.source_observed before).2 entry (List.mem_of_mem_tail member)
  have sourceRead : ((cstringAt before.image.dynamic.pool.offset before.image.dynamic.pool.size
      entry.row.2.1.val).run source).value = .ok text.val := by
    unfold EntryObserved at observed
    split at observed
    · obtain ⟨actual,same,read⟩ := observed
      have equal := Option.some.inj (named.symm.trans same)
      subst actual
      exact read
    · rw [named] at observed
      contradiction
  obtain ⟨sourceField,sourceAt,inside,_,room⟩ := cstringAt_success _ _ _ _ _ sourceRead
  have poolFits := sourceField.fits
  rw [sourceAt] at poolFits
  have growth : source.size ≤ (exchange (emit before.image.order p)
      (pair before.image.header.phoff.val choice).1 (pair before.image.header.phoff.val choice).2).size := by
    change source.size ≤ p.sink+p.width
    have := p.placed
    omega
  apply readText_prefix _ _ _ _ text (by omega) (by omega)
  intro j bound
  apply emitted_demand before p choice rowsFit accepted
    (before.image.dynamic.pool.offset+entry.row.2.1.val+j,(text.val++[0])[j])
  · have dynamicMember : (before.image.dynamic.pool.offset+entry.row.2.1.val+j,
        (text.val++[0])[j]) ∈ dynamicDemands before := by
      apply List.mem_flatMap.mpr
      refine ⟨entry,member,?_⟩
      simp only [named,occurrence]
      apply List.mem_map.mpr
      exact ⟨((text.val++[0])[j],j),by simpa only [List.mk_mem_zipIdx_iff_getElem?] using
        (List.getElem?_eq_getElem bound),rfl⟩
    simpa only [demands,List.append_assoc] using List.mem_append_right
      [(before.image.dynamic.pool.offset,0),(before.image.dynamic.pool.offset+before.image.dynamic.pool.size-1,0)]
      (List.mem_append_left (versionDemands before) dynamicMember)
  · simp only [List.length_append,List.length_singleton] at bound
    omega
end ElfDenotation.RetainedTextPlacement
