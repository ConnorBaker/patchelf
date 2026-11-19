import NamedHashResources
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulSuccess GapInsertion

private def apartCheck (a n b m : Nat) : Bool := decide (a+n ≤ b ∨ b+m ≤ a)

def clearHashCheck
    (_c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (offset width : Nat) : Bool :=
  decide (offset+width ≤ source.size) &&
  apartCheck before.image.header.phoff.val (before.image.programs.length*56) offset width &&
  ((sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps).drop 17).all
    (fun pair => apartCheck pair.1 8 offset width) &&
  apartCheck (rw.offset.val-sourceBacking true source before mode path rw relro wi li)
    (requestedDynamicSize before mode path) offset width &&
  apartCheck (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path) offset width

theorem clearHashCheck_sound
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (checked : clearHashCheck c offset width = true) : ClearFor c ⟨offset,width⟩ := by
  simp only [clearHashCheck,apartCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  exact ⟨checked.1.1.1.1,checked.1.1.1.2,checked.1.1.2,checked.1.2,checked.2⟩

def hashMappingCheck
    (_c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (tag width : Nat) : Bool :=
  match selector before.image.dynamic.rows tag with
  | .ok (some address) => match mapped (segments before.image.programs) address width with
    | .ok offset => sourceOffsets before.image.programs rw rx wi ri
        (sourceBacking true source before mode path rw relro wi li)
        (requestedPoolSize before mode path) address width == [offset]
    | .error _ => true
  | _ => true

theorem hashMappingCheck_sound
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (checked : hashMappingCheck c tag width = true)
    (selected : selector before.image.dynamic.rows tag = .ok (some address))
    (old : mapped (segments before.image.programs) address width = .ok offset) :
    sourceOffsets before.image.programs rw rx wi ri
      (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path) address width = [offset] := by
  simpa only [hashMappingCheck,selected,old,beq_iff_eq] using checked

def sysvResourceCheck
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Bool :=
  hashMappingCheck c 4 8 && match SelectedHash.readSysVHeader source before.image with
  | .ok (some (_,h)) => hashMappingCheck c 4 (8+h.buckets.toNat*4+h.count.toNat*4)
  | .ok none => true
  | .error _ => false

def gnuResourceCheck
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Bool :=
  hashMappingCheck c 0x6ffffef5 16 && match SelectedHash.readGNUHeader source before.image with
  | .ok (some (_,h)) => hashMappingCheck c 0x6ffffef5
      (16+h.bloomCount.toNat*8+h.buckets.toNat*4+(before.hash.symbols.length-h.first.toNat)*4)
  | .ok none => true
  | .error _ => false

def hashSpanCheck
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Bool :=
  match hashSpans source before with
  | .error _ => false
  | .ok spans => spans.all fun pair => clearHashCheck c pair.1 pair.2

def hashResourceCheck
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Bool :=
  hashSpanCheck c && sysvResourceCheck c && gnuResourceCheck c

theorem hashResourceCheck_sound
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (checked : hashResourceCheck c = true) : HashResources c := by
  simp only [hashResourceCheck,Bool.and_eq_true] at checked
  obtain ⟨⟨spans,sysv⟩,gnu⟩ := checked
  constructor
  · cases read : hashSpans source before with
    | error message => simp [hashSpanCheck,read] at spans
    | ok hashes =>
      refine ⟨hashes,rfl,?_⟩
      simp only [hashSpanCheck,read,List.all_eq_true] at spans
      intro offset width member
      exact clearHashCheck_sound c (spans _ member)
  · intro tag address width offset query selected old
    rcases query with ⟨rfl,query⟩ | ⟨rfl,query⟩
    · simp only [sysvResourceCheck,Bool.and_eq_true] at sysv
      rcases query with rfl | ⟨off,h,header,rfl⟩
      · exact hashMappingCheck_sound c sysv.1 selected old
      · have full := sysv.2
        simp only [header] at full
        exact hashMappingCheck_sound c full selected old
    · simp only [gnuResourceCheck,Bool.and_eq_true] at gnu
      rcases query with rfl | ⟨off,h,header,rfl⟩
      · exact hashMappingCheck_sound c gnu.1 selected old
      · have full := gnu.2
        simp only [header] at full
        exact hashMappingCheck_sound c full selected old
end ElfDenotation.TypedGapInsertion
