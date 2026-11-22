import RunPaint
open Patchelf Elf ClassView StoredNeeded I386Image MappedPathSet PoolSource
namespace Pointwise
def support (target : PathNameSource) (pools : Moved.Pools) (occ : Moved.Occurrences) (rs : List Span) : E (List Span) := do
  let mut reads := rs
  for (role,pool) in pools do
    for (_,old) in occ do
      reads := spellingReadsAt role.pool pool old (roleNames target role true) ++ reads
  return reads

def eligible (b : SourceReads.File) (reads : List Span) (old : ByteArray) (area : Span) (i : Nat) :=
  let pos := area.pos+i
  i<old.size && pos<b.size && b.byte pos == old[i]? &&
    !reads.any (fun r => r.pos ≤ pos && pos < r.pos+r.len)

def scan (b : SourceReads.File) (reads : List Span) (occ : Moved.Occurrences) (seed : Words) : E Words := do
  let mut words := seed
  for (old,area) in occ do
    let t ← forIn [:old.size+1] (⟨none,words⟩ : State) fun i acc =>
      pure (.yield (next (close b) area.pos (eligible b reads old area) i acc))
    words := t.snd
  return words

private theorem step_eq (b : SourceReads.File) (reads : List Span) (old : ByteArray) (area : Span)
    (i : Nat) (acc : State) :
    (pure (.yield (next (close b) area.pos (eligible b reads old area) i acc)) : E (ForInStep State)) =
    if eligible b reads old area i then pure (.yield ⟨some (acc.fst.getD (area.pos+i)),acc.snd⟩)
    else match acc.fst with
      | some lo => pure (.yield ⟨none,close b lo (area.pos+i)::acc.snd⟩)
      | _ => pure (.yield ⟨acc.fst,acc.snd⟩) := by
  cases acc with | mk st ws => cases st <;> unfold next <;> split <;> rfl

theorem actual (b t ps os rs) : Moved.runs b t ps os rs = (do
    let reads ← support t ps os rs
    let ws ← scan b reads os []
    return (ws,reads)) := by
  simp only [Moved.runs,support,scan,bind_assoc,pure_bind,step_eq,eligible,close]
  rfl

def contains (b : SourceReads.File) (reads : List Span) (x : Nat) (o : ByteArray × Span) : Bool :=
  o.2.pos≤x && x<o.2.pos+o.1.size && eligible b reads o.1 o.2 (x-o.2.pos)

theorem describes (bs : ByteArray) (rs : List Span) (os : Moved.Occurrences) (seed : Words)
    (bound : ∀ o ∈ os, o.2.pos+o.1.size+1 ≤ bs.size) :
    ∃ ws, scan (SourceReads.actual bs) rs os seed=.ok ws ∧ ∀ x, assigned ws x =
      if os.any (contains (SourceReads.actual bs) rs x) then some 88 else assigned seed x := by
  induction os generalizing seed with
  | nil => exact ⟨seed,rfl,fun _ => rfl⟩
  | cons o tail ih =>
    rcases o with ⟨old,area⟩
    let b := SourceReads.actual bs
    let ok := eligible b rs old area
    have size := bound (old,area) (by simp)
    have last : ok old.size=false := by simp [ok,eligible]
    obtain ⟨third,oneRun,w⟩ := one area.pos old.size ok (close b) seed last
      (fun lo hi le lim => close_assigned bs lo hi le (by dsimp at size;omega))
    obtain ⟨all,more,read⟩ := ih third (fun o h => bound o (by simp [h]))
    refine ⟨all,?_,?_⟩
    · simp only [scan,List.forIn_cons,pure_bind] at more ⊢
      rw [oneRun]
      exact more
    · intro x
      rw [read,w,List.any_cons]
      simp only [contains,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
      change (if tail.any (contains b rs x) then some 88 else
        if area.pos≤x ∧ x<area.pos+old.size ∧ ok (x-area.pos) then some 88 else assigned seed x) = _
      by_cases h : tail.any (contains b rs x)=true <;>
        by_cases a : area.pos≤x ∧ x<area.pos+old.size ∧ ok (x-area.pos)=true <;>
        simp only [and_assoc,h,a,b,ok,or_true,false_or,ite_true,ite_false] at * <;> rfl

theorem assigned_runs (bs : ByteArray) {t ps os base ws rs}
    (bound : ∀ o ∈ os, o.2.pos+o.1.size+1≤bs.size)
    (observed : Moved.runs (SourceReads.actual bs) t ps os base=.ok (ws,rs)) :
    ∀ x, assigned ws x = if os.any (contains (SourceReads.actual bs) rs x) then some 88 else none := by
  rw [actual] at observed
  cases orig : support t ps os base with
  | error msg => simp [orig,bind,Except.bind] at observed
  | ok reads =>
    obtain ⟨writes,saw,meaning⟩ := describes bs reads os [] bound
    simp [orig,saw,bind,Except.bind,pure,Except.pure] at observed
    obtain ⟨rfl,rfl⟩ := observed
    exact meaning
end Pointwise
