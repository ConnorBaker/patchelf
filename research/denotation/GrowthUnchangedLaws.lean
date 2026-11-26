import GrowthEditLaws

namespace ElfDenotation.Growth

theorem list_mapM_success (reader : α → GrowRead β) (file : Buffer)
    (items : List α) (values : List β)
    (success : ((items.mapM reader).run file).value = .ok values) :
    List.Forall₂ (fun item value => ((reader item).run file).value = .ok value)
      items values := by
  induction items generalizing values with
  | nil =>
    simp only [List.mapM_nil, GrowRead.value_pure_instance] at success
    cases success
    exact .nil
  | cons head tail ih =>
    rw [List.mapM_cons] at success
    obtain ⟨value,headRead,rest⟩ := GrowRead.value_bind_success _ _ file values success
    obtain ⟨others,tailRead,result⟩ := GrowRead.value_bind_success _ _ file values rest
    simp only [GrowRead.value_pure_instance] at result
    cases result
    exact .cons headRead (ih others tailRead)

theorem list_mapM_same_values (reader : α → GrowRead β) (source target : Buffer)
    (items : List α) (values : List β)
    (sourceRead : ((items.mapM reader).run source).value = .ok values)
    (targetRead : ((items.mapM reader).run target).value = .ok values) :
    ∀ item ∈ items, ((reader item).run target).value = ((reader item).run source).value := by
  have left := list_mapM_success reader source items values sourceRead
  have right := list_mapM_success reader target items values targetRead
  clear sourceRead targetRead
  induction left with
  | nil => simp
  | cons first rest ih =>
    cases right with
    | cons first' rest' =>
      intro item member
      rcases List.mem_cons.mp member with same | member
      · subst item
        exact first'.trans first.symm
      · exact ih rest' item member

theorem unchangedAt_components (file : Buffer) (shape : Layout) (loadIndex sectionIndex : Nat)
    (segments : List Segment) (sections : List Section) (dynamic : List (Nat × Nat))
    (success : ((unchangedAt shape loadIndex sectionIndex).run file).value =
      .ok (segments,sections,dynamic)) :
    (((shape.segments.toList.zipIdx.filter (fun (pair : SegmentRef × Nat) => pair.2 != loadIndex)).mapM
      (fun (pair : SegmentRef × Nat) => pair.1.meaning)).run file).value = .ok segments ∧
    (((shape.sections.toList.zipIdx.filter (fun (pair : SectionRef × Nat) => pair.2 != sectionIndex)).mapM
      (fun (pair : SectionRef × Nat) => pair.1.meaning)).run file).value = .ok sections ∧
    (((shape.dynamicEntries.toList.filter
      (fun (entry : DynamicRef) => entry.tag != 5 && entry.tag != 10 && entry.tag != 29)).mapM
      (fun (entry : DynamicRef) => do return (entry.tag,← r64 entry.value.offset))).run file).value = .ok dynamic := by
  unfold unchangedAt at success
  obtain ⟨segs,segsRead,rest⟩ := GrowRead.value_bind_success _ _ file _ success
  obtain ⟨secs,secsRead,rest⟩ := GrowRead.value_bind_success _ _ file _ rest
  obtain ⟨dyn,dynRead,result⟩ := GrowRead.value_bind_success _ _ file _ rest
  simp only [GrowRead.value_pure_instance] at result
  have same := Except.ok.inj result
  cases same
  exact ⟨segsRead,secsRead,dynRead⟩

theorem unchangedAt_success_pair (file : Buffer) (p : Plan file) :
    ∃ values,
      ((unchangedAt p.source.layout p.placement.loadIndex p.source.dynstrSection).run file).value = .ok values ∧
      ((unchangedAt p.source.layout p.placement.loadIndex p.source.dynstrSection).run
        (execute file p)).value = .ok values := by
  have readable := p.admitted.valuesReadable
  change ((unchangedAt p.source.layout p.placement.loadIndex p.source.dynstrSection).run file).value.isOk = true at readable
  cases result : ((unchangedAt p.source.layout p.placement.loadIndex p.source.dynstrSection).run file).value with
  | error message => rw [result] at readable; cases readable
  | ok values =>
    exact ⟨values,rfl,by rw [unchangedAt_execute]; exact result⟩

theorem unchangedSegment_member_execute (file : Buffer) (p : Plan file)
    (ref : SegmentRef) (index : Nat)
    (member : (ref,index) ∈ p.source.layout.segments.toList.zipIdx)
    (different : index ≠ p.placement.loadIndex) :
    (ref.meaning.run (execute file p)).value = (ref.meaning.run file).value := by
  obtain ⟨⟨segments,sections,dynamic⟩,source,target⟩ := unchangedAt_success_pair file p
  have sourceParts := unchangedAt_components file _ _ _ segments sections dynamic source
  have targetParts := unchangedAt_components (execute file p) _ _ _ segments sections dynamic target
  apply list_mapM_same_values (fun (pair : SegmentRef × Nat) => pair.1.meaning)
    file (execute file p) _ segments sourceParts.1 targetParts.1 (ref,index)
  exact List.mem_filter.mpr ⟨member,by simpa using different⟩

theorem unchangedSection_member_execute (file : Buffer) (p : Plan file)
    (ref : SectionRef) (index : Nat)
    (member : (ref,index) ∈ p.source.layout.sections.toList.zipIdx)
    (different : index ≠ p.source.dynstrSection) :
    (ref.meaning.run (execute file p)).value = (ref.meaning.run file).value := by
  obtain ⟨⟨segments,sections,dynamic⟩,source,target⟩ := unchangedAt_success_pair file p
  have sourceParts := unchangedAt_components file _ _ _ segments sections dynamic source
  have targetParts := unchangedAt_components (execute file p) _ _ _ segments sections dynamic target
  apply list_mapM_same_values (fun (pair : SectionRef × Nat) => pair.1.meaning)
    file (execute file p) _ sections sourceParts.2.1 targetParts.2.1 (ref,index)
  exact List.mem_filter.mpr ⟨member,by simpa using different⟩

theorem unchangedSegment_execute (file : Buffer) (p : Plan file)
    (i : Fin p.source.layout.segments.size) (different : i.val ≠ p.placement.loadIndex) :
    ((p.source.layout.segments[i].meaning).run (execute file p)).value =
      ((p.source.layout.segments[i].meaning).run file).value := by
  apply unchangedSegment_member_execute file p _ i.val _ different
  rw [List.mk_mem_zipIdx_iff_getElem?]
  simp

theorem unchangedSection_execute (file : Buffer) (p : Plan file)
    (i : Fin p.source.layout.sections.size) (different : i.val ≠ p.source.dynstrSection) :
    ((p.source.layout.sections[i].meaning).run (execute file p)).value =
      ((p.source.layout.sections[i].meaning).run file).value := by
  apply unchangedSection_member_execute file p _ i.val _ different
  rw [List.mk_mem_zipIdx_iff_getElem?]
  simp

theorem unchangedDynamic_execute (file : Buffer) (p : Plan file)
    (entry : DynamicRef) (member : entry ∈ p.source.layout.dynamicEntries.toList)
    (notStrtab : entry.tag ≠ 5) (notStrsz : entry.tag ≠ 10) (notRunpath : entry.tag ≠ 29) :
    ((r64 entry.value.offset).run (execute file p)).value =
      ((r64 entry.value.offset).run file).value := by
  obtain ⟨⟨segments,sections,dynamic⟩,source,target⟩ := unchangedAt_success_pair file p
  have sourceParts := unchangedAt_components file _ _ _ segments sections dynamic source
  have targetParts := unchangedAt_components (execute file p) _ _ _ segments sections dynamic target
  have same := list_mapM_same_values
    (fun (entry : DynamicRef) => do return (entry.tag,← r64 entry.value.offset))
    file (execute file p) _ dynamic sourceParts.2.2 targetParts.2.2 entry
    (List.mem_filter.mpr ⟨member,by simp [notStrtab,notStrsz,notRunpath]⟩)
  simp only [GrowRead.value_bind] at same
  cases a : ((r64 entry.value.offset).run (execute file p)).value <;>
    cases b : ((r64 entry.value.offset).run file).value <;>
    simp_all [GrowRead.value_pure_instance, Bind.bind, Except.bind]

#print axioms unchangedSegment_execute
#print axioms unchangedSection_execute
#print axioms unchangedDynamic_execute
end ElfDenotation.Growth
