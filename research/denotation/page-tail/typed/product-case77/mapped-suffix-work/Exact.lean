import Range
import Hull
open Patchelf Elf ClassView

private def step (ls : List LoadPages) (sz : Nat) (objs : List Span) (field : Span) (l : LoadPages)
    (i : Nat) (s : List Span) : Except String (ForInStep (List Span)) := do
  let off := field.pos+i
  if l.fileBase ≤ off && off < l.fileBase+l.fileVA.len then
    let va := l.fileVA.pos+(off-l.fileBase)
    if objs.any (fun r => r.pos ≤ va && va < r.pos+r.len) then
      if (← initialOffset ls sz va) == some off then return .yield (⟨off,1⟩::s)
  return .yield s

private theorem step_clip (ls : List LoadPages) (sz : Nat) (objs : List Span) (f : Span)
    (l : LoadPages) (s : List Span) :
    let low := (objs.map Span.pos).min?.getD 0
    let high := (objs.map fun o => o.pos+o.len).max?.getD 0
    let lo := l.fileBase+(low-l.fileVA.pos)-f.pos
    let hi := min f.len (l.fileBase+min l.fileVA.len (high-l.fileVA.pos)-f.pos)
    forIn [:f.len] s (step ls sz objs f l) = forIn [min lo hi:hi] s (step ls sz objs f l) := by
  dsimp only
  apply Tail.forIn_clip _ _ _ (by omega) (by omega)
  intro i inside outside state
  unfold step
  dsimp only
  split
  · rename_i mapped
    simp only [Bool.and_eq_true,decide_eq_true_eq] at mapped
    split
    · rename_i hit
      obtain ⟨o,mem,cell⟩ := List.any_eq_true.mp hit
      simp only [Bool.and_eq_true,decide_eq_true_eq] at cell
      have low := List.min?_getD_le_of_mem (k:=0) (List.mem_map.mpr ⟨o,mem,(rfl : o.pos=o.pos)⟩ : o.pos ∈ objs.map Span.pos)
      have high := List.le_max?_getD_of_mem (k:=0) (List.mem_map.mpr ⟨o,mem,rfl⟩ : o.pos+o.len ∈ objs.map (fun r => r.pos+r.len))
      omega
    · rfl
  · rfl

theorem mapped_eq_hull (ls : List LoadPages) (sz : Nat) (objs fields : List Span) :
    mappedObjectReads ls sz objs fields = hull ls sz objs fields := by
  unfold mappedObjectReads hull
  dsimp only
  simp only [pure_bind]
  congr 1
  congr 1
  funext f s
  congr 1
  congr 1
  funext l state
  congr 1
  exact step_clip ls sz objs f l state
