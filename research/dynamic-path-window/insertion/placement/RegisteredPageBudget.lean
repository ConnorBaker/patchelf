import PageRehome
namespace ElfDenotation.PageRehome

/-- The elected page sizes are nested. Keeping the 4 KiB lower boundary
therefore keeps both coarser lower boundaries. -/
theorem registered_budget :
    (∃ e, accepts [4096,16384,65536] start inside preceding width e) ↔
      width - inside ≤ min preceding (start % 4096) := by
  rw [← feasible_iff (pages := [4096,16384,65536]) (by simp)]
  have residue (q : Nat) (divides : 4096 ∣ q) : start % 4096 ≤ start % q := by
    rw [← Nat.mod_mod_of_dvd start divides]
    exact Nat.mod_le _ _
  have at16 := residue 16384 (by decide)
  have at64 := residue 65536 (by decide)
  have range := Nat.mod_le start 4096
  simp [feasible]
  omega

end ElfDenotation.PageRehome
