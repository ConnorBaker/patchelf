import ValueWP
import Init.Data.Vector.Monadic

namespace ElfDenotation.Growth.WPComparison
open Lean.Order Std.WP Std.Internal

abbrev SegmentGood (file : Buffer) (segment : Segment) : Prop :=
  segment.fileSize ≤ segment.memorySize ∧
  segment.virtualAddress + segment.memorySize ≤ 2^64 ∧
  segment.fileOffset + segment.fileSize ≤ file.size

def segmentStep (segment : Segment) (_ : Unit) : GrowRead (ForInStep Unit) := do
  GrowRead.require (segment.fileSize ≤ segment.memorySize &&
    segment.virtualAddress+segment.memorySize ≤ 2^64) "invalid segment sizes"
  let _ ← GrowRead.checkSpan (⟨segment.fileOffset⟩ : Span segment.fileSize)
  pure (.yield ())

theorem segmentStep_value (file : Buffer) (segment : Segment) :
    ((segmentStep segment ()).run file).value =
      if SegmentGood file segment then .ok (.yield ())
      else if segment.fileSize ≤ segment.memorySize ∧
        segment.virtualAddress+segment.memorySize ≤ 2^64 then
          .error "span exceeds file"
        else .error "invalid segment sizes" := by
  by_cases a : segment.fileSize ≤ segment.memorySize <;>
    by_cases b : segment.virtualAddress+segment.memorySize ≤ 2^64 <;>
    by_cases c : segment.fileOffset+segment.fileSize ≤ file.size <;>
    simp [segmentStep,GrowRead.value_require,
      GrowRead.checkSpan,Span.Fits,GrowRead.value_pure_instance,
      SegmentGood,a,b,c,Bind.bind,Except.bind]

theorem validateSegments_partial (file : Buffer) (segments : Vector Segment n) :
    (letI := valueWP file
     wp (validateSegments segments)
       (fun _ => ∀ segment ∈ segments.toList, SegmentGood file segment) (fun _ => True)) := by
  letI := valueWP file
  let inv := fun (pref _suff : List Segment) (_ : Unit) =>
    ∀ segment ∈ pref, SegmentGood file segment
  have loop : Triple (forIn segments.toArray () segmentStep) (inv [] segments.toList ())
      (fun _ => inv segments.toList [] ()) (fun _ => True) := by
    simpa only [ForIn.toList_array,Vector.toList,inv] using (Spec.forIn_pure (xs := segments.toArray) (init := ()) (f := segmentStep) inv (eposts := fun _ => True) (by
      intro pref cur suff decomposition state
      constructor
      intro prior
      change wp ((segmentStep cur state).run file).value _ _
      cases state
      rw [segmentStep_value]
      split
      · rename_i good
        change ∀ segment ∈ pref ++ [cur], SegmentGood file segment
        intro segment member
        rcases List.mem_append.mp member with old | current
        · exact prior segment old
        · have same : segment = cur := List.mem_singleton.mp current
          simpa [same] using good
      · split <;> trivial))
  have result := loop.le_wp (by simp [inv])
  change wp (forIn segments.toArray () segmentStep >>= fun _ => pure ()) _ _
  apply WPMonad.bind_le_wp_bind (m := GrowRead)
  exact result


theorem validateSegments_total (file : Buffer) (segments : Vector Segment n)
    (good : ∀ segment ∈ segments.toList, SegmentGood file segment) :
    (letI := valueWP file
     wp (validateSegments segments) (fun _ => True) (fun _ => False)) := by
  letI := valueWP file
  let inv := fun (_pref suff : List Segment) (_ : Unit) =>
    ∀ segment ∈ suff, SegmentGood file segment
  have loop : Triple (forIn segments.toArray () segmentStep) (inv [] segments.toList ())
      (fun _ => inv segments.toList [] ()) (fun _ => False) := by
    simpa only [ForIn.toList_array,Vector.toList,inv] using
      (Spec.forIn_pure (xs := segments.toArray) (init := ()) (f := segmentStep)
        inv (eposts := fun _ => False) (by
      intro pref cur suff decomposition state
      constructor
      intro remaining
      change wp ((segmentStep cur state).run file).value _ _
      cases state
      rw [segmentStep_value,ite_eq_left (remaining cur (by simp))]
      change ∀ segment ∈ suff, SegmentGood file segment
      intro segment member
      exact remaining segment (List.mem_cons_of_mem cur member)))
  have result : wp (forIn segments.toArray () segmentStep) (fun _ => True)
      (fun _ => False) := loop.entails_wp_of_post (fun _ _ => True.intro) good
  change wp (forIn segments.toArray () segmentStep >>= fun _ => pure ()) _ _
  exact WPMonad.bind_le_wp_bind (m := GrowRead) _ _ _ _ result

theorem validateSegments_iff (file : Buffer) (segments : Vector Segment n) :
    ((validateSegments segments).run file).value = .ok () ↔
      ∀ segment ∈ segments.toList, SegmentGood file segment := by
  constructor
  · intro success
    have result := validateSegments_partial file segments
    change wp ((validateSegments segments).run file).value _ _ at result
    rw [success] at result
    exact result
  · intro good
    exact (success_iff_wp file (validateSegments segments)).mpr
      (validateSegments_total file segments good)

theorem validateSegments_bounds (file : Buffer) (segments : Vector Segment n)
    (success : ((validateSegments segments).run file).value = .ok ())
    (i : Fin n) : SegmentGood file segments[i] := by
  exact (validateSegments_iff file segments).mp success _
    (by simp only [Vector.mem_toList_iff]; exact Vector.getElem_mem i.isLt)

abbrev SectionGood (file : Buffer) (sec : Section) : Prop :=
  sec.kind ≠ 8 → sec.fileOffset + sec.size ≤ file.size

def sectionStep (sec : Section) (_ : Unit) : GrowRead (ForInStep Unit) := do
  if sec.kind != 8 then
    let _ ← GrowRead.checkSpan (⟨sec.fileOffset⟩ : Span sec.size)
  pure (.yield ())

theorem sectionStep_value (file : Buffer) (sec : Section) :
    ((sectionStep sec ()).run file).value =
      if SectionGood file sec then .ok (.yield ())
      else .error "span exceeds file" := by
  by_cases kind : sec.kind = 8 <;>
    by_cases fits : sec.fileOffset+sec.size ≤ file.size <;>
    simp [sectionStep,GrowRead.checkSpan,Span.Fits,
      GrowRead.value_pure_instance,SectionGood,kind,fits,Bind.bind,Except.bind]

theorem validateSections_partial (file : Buffer) (sections : Vector Section n) :
    (letI := valueWP file
     wp (validateSections sections)
       (fun _ => ∀ sec ∈ sections.toList, SectionGood file sec) (fun _ => True)) := by
  letI := valueWP file
  let inv := fun (pref _suff : List Section) (_ : Unit) =>
    ∀ sec ∈ pref, SectionGood file sec
  have loop : Triple (forIn sections.toArray () sectionStep) (inv [] sections.toList ())
      (fun _ => inv sections.toList [] ()) (fun _ => True) := by
    simpa only [ForIn.toList_array,Vector.toList,inv] using (Spec.forIn_pure (xs := sections.toArray) (init := ()) (f := sectionStep) inv (eposts := fun _ => True) (by
      intro pref cur suff decomposition state
      constructor
      intro prior
      change wp ((sectionStep cur state).run file).value _ _
      cases state
      rw [sectionStep_value]
      split
      · rename_i good
        change ∀ sec ∈ pref ++ [cur], SectionGood file sec
        intro sec member
        rcases List.mem_append.mp member with old | current
        · exact prior sec old
        · have same : sec = cur := List.mem_singleton.mp current
          simpa [same] using good
      · trivial))
  have result := loop.le_wp (by simp [inv])
  change wp (forIn sections.toArray () sectionStep >>= fun _ => pure ()) _ _
  apply WPMonad.bind_le_wp_bind (m := GrowRead)
  exact result


theorem validateSections_total (file : Buffer) (sections : Vector Section n)
    (good : ∀ sec ∈ sections.toList, SectionGood file sec) :
    (letI := valueWP file
     wp (validateSections sections) (fun _ => True) (fun _ => False)) := by
  letI := valueWP file
  let inv := fun (_pref suff : List Section) (_ : Unit) =>
    ∀ sec ∈ suff, SectionGood file sec
  have loop : Triple (forIn sections.toArray () sectionStep) (inv [] sections.toList ())
      (fun _ => inv sections.toList [] ()) (fun _ => False) := by
    simpa only [ForIn.toList_array,Vector.toList,inv] using
      (Spec.forIn_pure (xs := sections.toArray) (init := ()) (f := sectionStep)
        inv (eposts := fun _ => False) (by
      intro pref cur suff decomposition state
      constructor
      intro remaining
      change wp ((sectionStep cur state).run file).value _ _
      cases state
      rw [sectionStep_value,ite_eq_left (remaining cur (by simp))]
      change ∀ sec ∈ suff, SectionGood file sec
      intro sec member
      exact remaining sec (List.mem_cons_of_mem cur member)))
  have result : wp (forIn sections.toArray () sectionStep) (fun _ => True)
      (fun _ => False) := loop.entails_wp_of_post (fun _ _ => True.intro) good
  change wp (forIn sections.toArray () sectionStep >>= fun _ => pure ()) _ _
  exact WPMonad.bind_le_wp_bind (m := GrowRead) _ _ _ _ result

theorem validateSections_iff (file : Buffer) (sections : Vector Section n) :
    ((validateSections sections).run file).value = .ok () ↔
      ∀ sec ∈ sections.toList, SectionGood file sec := by
  constructor
  · intro success
    have result := validateSections_partial file sections
    change wp ((validateSections sections).run file).value _ _ at result
    rw [success] at result
    exact result
  · intro good
    exact (success_iff_wp file (validateSections sections)).mpr
      (validateSections_total file sections good)

theorem validateSections_bounds (file : Buffer) (sections : Vector Section n)
    (success : ((validateSections sections).run file).value = .ok ())
    (i : Fin n) : SectionGood file sections[i] := by
  exact (validateSections_iff file sections).mp success _
    (by simp only [Vector.mem_toList_iff]; exact Vector.getElem_mem i.isLt)

#print axioms sectionStep_value
#print axioms validateSections_iff
#print axioms validateSections_bounds

#print axioms segmentStep_value
#print axioms validateSegments_partial
#print axioms validateSegments_total
#print axioms validateSegments_iff
#print axioms validateSegments_bounds
end ElfDenotation.Growth.WPComparison
