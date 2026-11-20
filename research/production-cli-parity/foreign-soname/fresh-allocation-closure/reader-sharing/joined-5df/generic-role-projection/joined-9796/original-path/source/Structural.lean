import Intrinsic

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

/-- Positive observations of the actual original header interpretation. -/
structure RootBacking (r : Read) (ss : List Span) (size : Nat) : Prop where
  ehdr : r.head.v.ehdr ∈ ss
  pht : r.head.v.pht ∈ ss
  sht : r.head.v.sht ∈ ss
  dyn : r.head.dyn.file.pos + r.head.dyn.file.len ≤ size

theorem protected_by_set (r : Read) (ss : List Span) (i : Nat) (roots : RootBacking r ss src.size)
    (mem : q ∈ (r.added i).removalFrame ss) : q ∈ (makePlan src r ss).frame := by
  simp only [Read.removalFrame,Read.added,Read.removalSource,RemovalSource.protected,View.compactionReads,List.mem_append,
    List.mem_cons,List.mem_nil_iff,or_false,List.mem_map,List.mem_filter] at mem
  simp only [makePlan,Plan.frame,List.mem_cons,List.mem_append,List.mem_filterMap]
  have sections (s : Section) (member : s ∈ r.head.v.sections.toList)
      (test : (s != r.head.dyn && s.kind != 8) = true) :
      ∃ a ∈ r.head.v.sections.toList,
        (if a != r.head.dyn && a.kind != 8 then some a.file else none) = some s.file :=
    ⟨s,member,by simp [test]⟩
  have programs (p : Segment) (member : p ∈ r.head.v.segments.toList)
      (test : (p.kind != 1 && p.kind != 2 && p.kind != 0x6474e552) = true) :
      ∃ a ∈ r.head.v.segments.toList,
        (if [1,2,0x6474e552].contains a.kind then none else some a.file) = some p.file := by
    refine ⟨p,member,?_⟩
    simp at test
    simp [test.1.1,test.1.2,test.2]
  grind [RootBacking.ehdr,RootBacking.pht,RootBacking.sht]

theorem intrinsic_reversal (source : Source v src text r ss i) (roots : RootBacking r ss src.size) :
    Reversal src r ss i := by
  have pathless := source_pathless source
  refine ⟨pathless,(source_tag source).1,(source_tag source).2,?_,prefix_geometry r ss i pathless⟩
  dsimp only
  intro q mem
  rcases List.mem_append.mp mem with retained | placed
  · exact .inl (protected_by_set r ss i roots retained)
  have filtered : (r.added i).rows.filter DynamicRows.retained = r.rows := by
    simp [Read.added,List.filter_append,DynamicRows.retained,pathless]
  have geom := roots.dyn
  have room := source.room
  rw [filtered] at placed
  simp [Read.added] at placed
  have tt : (Slot.tag == Slot.tag) = true := rfl
  right
  rcases placed with rfl|rfl <;> cases wide : r.head.v.format.wide <;>
    simp [Header.field,Format.dynamic,Schema.size,Schema.locate,Format.word,wide,tt] at room ⊢ <;> omega

end Patchelf.Elf.ClassView.StoredRunpath
