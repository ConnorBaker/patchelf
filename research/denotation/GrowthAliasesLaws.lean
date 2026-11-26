import GrowthAllocationLaws

namespace ElfDenotation.Growth

def mapStep (transform : α → β) : ForInStep α → ForInStep β
  | .done value => .done (transform value)
  | .yield value => .yield (transform value)

/-- A successful traversal transports through the same loop by transporting
its actual individual steps, including early termination. -/
theorem forIn_transport (items : List α) (source target : Buffer)
    (left right : α → β → GrowRead (ForInStep β)) (transform : β → β)
    (steps : ∀ item ∈ items, ∀ state result,
      ((left item state).run source).value = .ok result →
      ((right item (transform state)).run target).value = .ok (mapStep transform result))
    (initial final : β)
    (success : ((forIn items initial left).run source).value = .ok final) :
    ((forIn items (transform initial) right).run target).value = .ok (transform final) := by
  induction items generalizing initial final with
  | nil =>
    simp only [List.forIn_nil, GrowRead.value_pure_instance] at success ⊢
    cases success
    rfl
  | cons head tail ih =>
    rw [List.forIn_cons] at success ⊢
    obtain ⟨result,headRead,rest⟩ := GrowRead.value_bind_success _ _ source final success
    rw [GrowRead.value_bind, steps head (by simp) initial result headRead]
    cases result with
    | done value =>
      simp only [GrowRead.value_pure_instance] at rest
      cases rest
      rfl
    | yield value =>
      simp only [Bind.bind, Except.bind, mapStep]
      exact ih (fun item member => steps item (by simp [member])) value final rest

theorem uniqueValue_member (entries : Array DynamicRef) (tag : Nat) (span : Span 8)
    (success : uniqueValue entries tag = .ok span) (entry : DynamicRef)
    (member : entry ∈ entries.toList) (tagged : entry.tag = tag) : entry.value = span := by
  unfold uniqueValue at success
  split at success
  next found same =>
    have entryMember : entry ∈ (entries.filter (·.tag == tag)).toList := by
      simp only [Array.toList_filter]
      exact List.mem_filter.mpr ⟨member,by simp [tagged]⟩
    rw [same] at entryMember
    have equal : entry = found := by simpa using entryMember
    cases success
    simp [equal]
  next wrong => cases success


def replaceRunpath (request : List UInt8) (aliases : Array (Nat × List UInt8)) :=
  aliases.map fun pair => (pair.1,if pair.1 = 29 then request else pair.2)

def aliasEntry (base size : Nat) (entry : DynamicRef)
    (aliases : Array (Nat × List UInt8)) : GrowRead (ForInStep (Array (Nat × List UInt8))) := do
  if entry.tag == 1 || entry.tag == 14 || entry.tag == 15 || entry.tag == 29 then
    let index ← r64 entry.value.offset
    let text ← cstringAt base size index
    return .yield (aliases.push (entry.tag,text))
  else return .yield aliases

theorem aliasesAt_eq_forIn (entries : Array DynamicRef) (base size : Nat) :
    aliasesAt entries base size = forIn entries.toList #[] (aliasEntry base size) := by
  unfold aliasesAt
  simp only [bind_pure]
  rw [← Array.forIn_toList]
  rfl

theorem aliasEntry_execute (file : Buffer) (p : Plan file) (entry : DynamicRef)
    (member : entry ∈ p.source.layout.dynamicEntries.toList)
    (aliases : Array (Nat × List UInt8)) (result : ForInStep (Array (Nat × List UInt8)))
    (success : ((aliasEntry p.source.dynstrOffset p.source.dynstrSize entry aliases).run file).value = .ok result) :
    ((aliasEntry (p.placement.fileOffset file) (poolSize p.source p.request) entry
      (replaceRunpath p.request.data aliases)).run (execute file p)).value =
        .ok (mapStep (replaceRunpath p.request.data) result) := by
  unfold aliasEntry at success ⊢
  by_cases consumer : (entry.tag == 1 || entry.tag == 14 || entry.tag == 15 || entry.tag == 29) = true
  · simp only [consumer,ite_true] at success ⊢
    obtain ⟨index,indexRead,rest⟩ := GrowRead.value_bind_success _ _ file result success
    obtain ⟨text,textRead,last⟩ := GrowRead.value_bind_success _ _ file result rest
    simp only [GrowRead.value_pure_instance] at last
    cases last
    by_cases runpath : entry.tag = 29
    · have selected := (layout_uniqueValues file p.source.layout
        (observe_layout file p.source p.observed)).2.2
      have slot := uniqueValue_member _ 29 p.source.layout.runpath selected entry member runpath
      have targetRead := metadata_execute file p
        ⟨p.source.layout.runpath,p.source.dynstrSize⟩ (by simp [metadata])
      rw [GrowRead.value_bind,slot,targetRead]
      simp only [Bind.bind,Except.bind]
      rw [GrowRead.value_bind_def,freshCString_execute]
      simp [Bind.bind,Except.bind,GrowRead.value_pure_instance,mapStep,replaceRunpath,runpath]
    · have consumerTags : entry.tag = 1 ∨ entry.tag = 14 ∨ entry.tag = 15 ∨ entry.tag = 29 := by
        simpa only [Bool.or_eq_true,beq_iff_eq,or_assoc] using consumer
      have notStrtab : entry.tag ≠ 5 := by omega
      have notStrsz : entry.tag ≠ 10 := by omega
      have targetRead := unchangedDynamic_execute file p entry member notStrtab notStrsz runpath
      rw [GrowRead.value_bind,targetRead,indexRead]
      simp only [Bind.bind,Except.bind]
      rw [GrowRead.value_bind_def,oldCString_execute file p index text textRead]
      simp [Bind.bind,Except.bind,GrowRead.value_pure_instance,mapStep,replaceRunpath,runpath]
  · have inactive : (entry.tag == 1 || entry.tag == 14 || entry.tag == 15 || entry.tag == 29) = false :=
      Bool.eq_false_iff.mpr consumer
    simp only [inactive] at success ⊢
    cases success
    rfl

/-- Fresh aliases are computed by the same dynamic-consumer loop. Every old
consumer string is copied unchanged; the unique RUNPATH role receives the request. -/
theorem aliases_execute (file : Buffer) (p : Plan file) :
    ((aliasesAt p.source.layout.dynamicEntries (p.placement.fileOffset file)
      (poolSize p.source p.request)).run (execute file p)).value =
        .ok (replaceRunpath p.request.data p.source.aliases) := by
  have source := observe_aliases file p.source p.observed
  rw [aliasesAt_eq_forIn] at source ⊢
  have transported := forIn_transport p.source.layout.dynamicEntries.toList file (execute file p)
    (aliasEntry p.source.dynstrOffset p.source.dynstrSize)
    (aliasEntry (p.placement.fileOffset file) (poolSize p.source p.request))
    (replaceRunpath p.request.data)
    (fun entry member state result computed => aliasEntry_execute file p entry member state result computed)
    #[] p.source.aliases source
  simpa [replaceRunpath] using transported

#print axioms aliases_execute
end ElfDenotation.Growth
