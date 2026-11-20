theorem equal (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String) :
    before rows tag role missing = after rows tag role missing := by
  rw [coordinate]
  unfold after
  generalize rows.filter (fun row => row.1 == tag) = xs
  rcases xs with ⟨xs⟩
  cases xs with
  | nil => rfl
  | cons a rest =>
    rcases a with ⟨k,v⟩
    cases rest with
    | nil =>
      delta after.match_1
      simp
    | cons b bs => rfl

end CoordinateComparison
#print axioms CoordinateComparison.equal
