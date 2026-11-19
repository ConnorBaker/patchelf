import VersionWindowReplay
namespace ElfDenotation.VersionWindowReplay
open Growth Growth.FormatSpec ScalarDescriptionProbe SharedFormat LocalRoles
def Replays (s t : Except String α) := ∀ ⦃x⦄, s = .ok x → t = .ok x
private theorem bind_replay {s t : Except String α} {f g : α → Except String β}
    (h : Replays s t) (k : ∀a, Replays (f a) (g a)) : Replays (s >>= f) (t >>= g) := by
  intro x done'
  cases eq : s with
  | error msg => simp [eq,Bind.bind,Except.bind] at done'
  | ok a => simpa only [h eq,Bind.bind,Except.bind] using k a (by simpa only [eq,Bind.bind,Except.bind] using done')

private theorem row_at (decl : RowDecl R)
    (g : source.size ≤ target.size) (bytes : BytesAgree source target lo len)
    (a : lo ≤ p) (b : p+rowSize decl.schema ≤ lo+len) :
    Replays (decl.read source order p) (decl.read target order p) :=
  fun _ h => row_replay decl _ h g bytes a b

theorem need_decode {source target : Buffer} {order : ByteOrder} {oldPool newPool : Versions.Window}
    (growth : source.size ≤ target.size) (text : Texts source target oldPool newPool)
    (bytes : BytesAgree source target base size) (grow : size ≤ larger) :
    Replays (Versions.decode source order oldPool ⟨base,size⟩ count)
      (Versions.decode target order newPool ⟨base,larger⟩ count) := by
  unfold Versions.decode
  apply bind_replay _ (fun _ _ h => h)
  unfold Versions.readNeeds
  -- Re-enter the shared interpreter through its exact fixed-width adapter.
  rw [← SharedRelativeChain.need_adapter,← SharedRelativeChain.need_adapter]
  intro xs done'
  rw [← Nat.add_sub_of_le grow]
  apply walk_grow _ _ _ _ _ _ done'
  intro p r x low high enough read
  change base ≤ p at low
  change p+r ≤ base+size at high
  unfold Versions.needStep at read ⊢
  apply bind_replay (row_at Versions.needDecl growth bytes low (by change p+16 ≤ base+size; omega)) _ read
  intro head
  apply bind_replay (fun _ h => h)
  intro idx
  apply bind_replay (fun _ h => text idx _ h)
  intro label
  apply bind_replay (fun _ h => h)
  intro first
  dsimp only
  split
  · intro _ bad; cases bad
  · split
    · next valid =>
      rw [ite_eq_left (show first < r+(larger-size) by omega)]
      apply bind_replay _ (fun _ _ h => h)
      unfold Versions.readAux
      rw [← SharedRelativeChain.need_adapter,← SharedRelativeChain.need_adapter]
      rw [show r+(larger-size)-first = r-first+(larger-size) by omega]
      intro records found
      apply walk_grow _ _ _ _ _ _ found
      intro q room item inr endr width aux
      unfold Versions.auxStep at aux ⊢
      apply bind_replay (row_at Versions.auxDecl growth bytes (by omega) (by change q+16 ≤ base+size; omega)) _ aux
      intro row
      apply bind_replay (fun _ h => h)
      intro name
      apply bind_replay (fun _ h => text name _ h)
      intro x _ h
      exact h
    · intro _ bad; cases bad

theorem def_decode {source target : Buffer} {order : ByteOrder} {oldPool newPool : Versions.Window}
    (growth : source.size ≤ target.size) (text : Texts source target oldPool newPool)
    (bytes : BytesAgree source target base size) (grow : size ≤ larger) :
    Replays (SelectedVersionDefinitions.decode source order oldPool ⟨base,size⟩ count)
      (SelectedVersionDefinitions.decode target order newPool ⟨base,larger⟩ count) := by
  unfold SelectedVersionDefinitions.decode
  apply bind_replay _ (fun _ _ h => h)
  intro xs done'
  rw [← Nat.add_sub_of_le grow]
  apply walk_grow _ _ _ _ _ _ done'
  intro p r x low high enough read
  change base ≤ p at low
  change p+r ≤ base+size at high
  unfold SelectedVersionDefinitions.definitionStep at read ⊢
  apply bind_replay (row_at SelectedVersionDefinitions.definitionDecl growth bytes low (by change p+20 ≤ base+size; omega)) _ read
  intro row
  dsimp only
  let first := row.2.2.2.2.2.1.val
  by_cases valid : 0 < first ∧ first < r
  · have oldH : (decide (0 < first) && decide (first < r)) = true := by simp [valid.1,valid.2]
    have newH : (decide (0 < first) && decide (first < r+(larger-size))) = true := by
      simp [valid.1,show first < r+(larger-size) by omega]
    simp only [← show first = row.2.2.2.2.2.1.val from rfl,oldH,newH,require,ite_true,Bind.bind,Except.bind,Pure.pure,Except.pure]
    apply bind_replay _ (fun _ _ h => h)
    intro records found
    rw [show r+(larger-size)-first = r-first+(larger-size) by omega]
    apply walk_grow _ _ _ _ _ _ found
    intro q room item inr endr width aux
    unfold SelectedVersionDefinitions.auxStep at aux ⊢
    apply bind_replay (row_at SelectedVersionDefinitions.auxDecl growth bytes (by omega) (by change q+8 ≤ base+size; omega)) _ aux
    intro auxRow
    exact bind_replay (fun _ h => text _ _ h) (fun _ _ h => h)
  · have no : (decide (0 < first) && decide (first < r)) = false := by simpa using valid
    intro _ h
    simp only [← show first = row.2.2.2.2.2.1.val from rfl,no,require,Bool.false_eq_true,ite_false,Bind.bind,Except.bind] at h
    cases h

theorem need_both (s t : Buffer) (order : ByteOrder) (a b : Versions.Window)
    (old oldSect fresh freshSect : Versions.Window) (count : Nat)
    (growth : s.size ≤ t.size) (text : Texts s t a b)
    (runtimeBytes : BytesAgree s t old.offset old.size) (runtimeStart : fresh.offset = old.offset)
    (runtimeGrow : old.size ≤ fresh.size) (sectionBytes : BytesAgree s t oldSect.offset oldSect.size)
    (sectionStart : freshSect.offset = oldSect.offset) (sectionGrow : oldSect.size ≤ freshSect.size) :
    Replays (Versions.decodeBoth s order a old a oldSect count) (Versions.decodeBoth t order b fresh b freshSect count) := by
  cases old; cases oldSect; cases fresh; cases freshSect
  dsimp only at *
  subst_vars
  unfold Versions.decodeBoth
  apply bind_replay (need_decode growth text runtimeBytes runtimeGrow)
  intro rows
  exact bind_replay (need_decode growth text sectionBytes sectionGrow) (fun _ _ h => h)

end ElfDenotation.VersionWindowReplay
