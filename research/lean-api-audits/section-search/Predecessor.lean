import Patchelf.Elf.ElfFile
open Patchelf.Elf
theorem old_eq_core (sections : Array Section) (p : Section → Bool) :
    ElfFile.firstIdxWhereIn sections p = sections.findIdx? p := by
  suffices ∀ i, ElfFile.firstIdxWhereIn.go sections p i = Array.findIdx?.loop p sections i from this 0
  intro i
  induction i using ElfFile.firstIdxWhereIn.go.induct sections p with
  | case1 i bound hit =>
    rw [ElfFile.firstIdxWhereIn.go.eq_def,Array.findIdx?.loop.eq_def]
    simp only [dif_pos bound,if_pos hit]
  | case2 i bound miss ih =>
    rw [ElfFile.firstIdxWhereIn.go.eq_def,Array.findIdx?.loop.eq_def]
    simpa only [dif_pos bound,if_neg miss] using ih
  | case3 i outside =>
    rw [ElfFile.firstIdxWhereIn.go.eq_def,Array.findIdx?.loop.eq_def]
    simp only [dif_neg outside]

theorem duplicate_first (s : Section) (p : Section → Bool) (hit : p s = true) :
    ElfFile.firstIdxWhereIn #[s,s] p = some 0 := by
  rw [old_eq_core]
  simp [List.findIdx?_cons,hit]

theorem absent (sections : Array Section) :
    ElfFile.firstIdxWhereIn sections (fun _ => false) = none := by
  rw [old_eq_core,Array.findIdx?_eq_none_iff]
  simp
#print axioms old_eq_core
#print axioms duplicate_first
#print axioms absent
