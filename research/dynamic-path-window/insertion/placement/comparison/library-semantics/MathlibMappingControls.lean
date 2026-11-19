import MathlibMappingProbe
namespace ElfDenotation.MathlibMappingControls
private def owner : Segment := ⟨1,5,100,10,4,4⟩
private def overlap : Segment := ⟨1,6,201,13,10,10⟩
private def left : Segment := ⟨1,5,100,10,2,2⟩
private def right : Segment := ⟨1,5,102,12,2,2⟩

example : mapped #[owner] 12 2 = .ok 102 := by rfl
example : mapped #[owner,overlap] 12 2 = .ok 102 := by rfl
example : mapped #[overlap,owner] 12 2 = .ok 102 := by rfl
example : ([owner,owner].toFinset).card = 1 := by decide
example : mapped #[owner,owner] 12 2 =
    .error "virtual range has no unique file-backed LOAD mapping" := by rfl
example : ([102,102].toFinset).card = 1 := by decide
example : SharedLoadGeometry.uniqueOffset [102,102] =
    .error "virtual range has no unique file-backed LOAD mapping" := by rfl
example : Set.Ico (10:Nat) 14 ⊆ Set.Ico 10 12 ∪ Set.Ico 12 14 :=
  Set.Ico_subset_Ico_union_Ico
example : mapped #[left,right] 10 4 =
    .error "virtual range has no unique file-backed LOAD mapping" := by rfl
example : Set.Ico (9:Nat) 9 ⊆ Set.Ico 10 14 := by simp
example : mapped #[owner] 9 0 =
    .error "virtual range has no unique file-backed LOAD mapping" := by rfl
example : mapped #[owner] 14 0 = .ok 104 := by rfl

#eval mapped #[owner,overlap] 12 2
#eval mapped #[owner,owner] 12 2
#eval mapped #[left,right] 10 4
#eval mapped #[owner] 9 0
#eval mapped #[owner] 14 0
end ElfDenotation.MathlibMappingControls
