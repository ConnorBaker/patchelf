import ElfTheory.FirstPath
open Editor.Header

namespace SectionSeparation

/-- File bytes occupied by one directory entry. NULL describes no section. -/
def extent (s : Entry) : Area :=
  if s.kind == 0 || s.kind == 8 then ⟨s.file.pos,0⟩ else s.file

def apart (a b : Area) : Prop := a.overlaps b = false

theorem apart_iff (a b : Area) : apart a b ↔
    ¬ ∃ k, a.pos ≤ k ∧ k < a.stop ∧ b.pos ≤ k ∧ k < b.stop := by
  have yes : a.overlaps b = true ↔ ∃ k, a.pos ≤ k ∧ k < a.stop ∧ b.pos ≤ k ∧ k < b.stop := by
    simp only [Area.overlaps, Bool.and_eq_true, decide_eq_true_eq, Area.stop]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hab⟩,hba⟩
      have ab := of_decide_eq_true hab
      have ba := of_decide_eq_true hba
      exact ⟨max a.pos b.pos,by omega⟩
    · rintro ⟨k,h⟩
      exact ⟨⟨⟨by omega,by omega⟩, decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩
  simp [apart, ←yes]

/-- In the trial's overlapping-or-adjacent domain, any positive wire assigned a
    separate section must start exactly at the end of the fresh pool. -/
theorem disjoint_wire {base n i k : Nat} (bound : i ≤ n) (positive : 0 < k) :
    apart ⟨base,n⟩ ⟨base+i,k⟩ ↔ i = n := by
  rw [apart_iff]
  simp only [Area.stop]
  constructor
  · intro none
    apply Classical.byContradiction
    intro ne
    exact none ⟨base+i,by omega⟩
  · rintro rfl ⟨x,h⟩
    omega

/-- Exactly the pairs changed by the assignment have to be newly separated. -/
theorem assigned (original : List Entry) (assign : Entry → Entry)
    (before : original.Pairwise fun a b => apart (extent a) (extent b)) :
    (original.map assign).Pairwise (fun a b => apart (extent a) (extent b)) ↔
      original.Pairwise (fun a b =>
        (extent (assign a) ≠ extent a ∨ extent (assign b) ≠ extent b) →
          apart (extent (assign a)) (extent (assign b))) := by
  rw [List.pairwise_map]
  constructor
  · intro h
    apply h.imp
    intro a b separated _
    exact separated
  · exact fun changed => before.imp₂ (fun a b old check => by
      by_cases ha : extent (assign a) = extent a
      · by_cases hb : extent (assign b) = extent b
        · simpa only [ha,hb] using old
        · exact check (.inr hb)
      · exact check (.inl ha)) changed

open ElfTheory ElfTheory.FirstPath

/-- Transfer from the original rows and their assigned footprints to the freshly
    decoded sections in the actual published plan. -/
theorem published {c : Option Rebind} (p : Plan src name c) (f : Removal.Original p.output true)
    (fresh : p.Matches f)
    (before : p.original.root.sections.toList.Pairwise fun a b => apart (extent a) (extent b)) :
    let assign := fun (s : Entry) =>
      if s.base == p.pool.base then {s with file := ⟨p.pos,p.payload.size⟩, va := p.va, extent := p.payload.size}
      else if s.base == p.tail.base then {s with file := p.tailArea} else c.elim s (fun v => v.entry s false)
    (f.root.sections.toList.Pairwise fun a b => apart (extent a) (extent b)) ↔
      p.original.root.sections.toList.Pairwise (fun a b =>
        (extent (assign a) ≠ extent a ∨ extent (assign b) ≠ extent b) →
          apart (extent (assign a)) (extent (assign b))) := by
  rw [fresh.2.2.1, Plan.sections, Array.toList_map]
  apply assigned _ _ before

end SectionSeparation

def main (paths : List String) : IO Unit := do
  for path in paths do
    let file ← IO.FS.readBinFile path
    match Editor.Section.rows file false with
    | .error why => IO.println s!"{path} unavailable {why}"
    | .ok (_, rows) =>
      let bad := rows.toList.zipIdx.flatMap fun (a,i) =>
        rows.toList.zipIdx.filterMap fun (b,j) =>
          if i < j && (SectionSeparation.extent a).overlaps (SectionSeparation.extent b)
          then some (i,j) else none
      IO.println s!"{path} {bad}"
