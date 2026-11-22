import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf ClassView InitialLoadTail
namespace PublicAdd
variable {ε α : Type}
theorem bindOK {v : Except ε α} {k : α → Except ε β}
    (h : v >>= k = .ok y) : ∃ x, v = .ok x ∧ k x = .ok y := by
  cases v with
  | error e => contradiction
  | ok x => exact ⟨x,rfl,h⟩

private theorem every (act : α → Except String Unit) (xs : List α)
    (h : ((do for x in xs do act x) : Except String Unit) = .ok ()) : ∀ x ∈ xs, act x = .ok () := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forIn_cons] at h
    cases g : act a with
    | error e => rw [g] at h; contradiction
    | ok val =>
      cases val
      have tail : ((do for x in xs do act x) : Except String Unit) = .ok () := by
        rw [g] at h
        exact h
      intro x mem
      rcases List.mem_cons.mp mem with rfl | k
      · exact g
      · exact ih tail x k

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def ReadsAt (v : View) (b : ByteArray) (mode : ProgramTableUse) (reads : List (Span × ObjectPayload)) : Prop :=
  ∃ ls pht, activation v b mode = .ok (ls,pht) ∧ ∀ s w, (s,w) ∈ reads → objectPayload v b ls s = .ok w

theorem retainsWorld (h : retain ds v out = .ok ()) (inMode : (mode,reads) ∈ ds) :
    ReadsAt v out mode reads := by
  unfold retain at h
  let row (ls : List LoadPages) (r : Span × ObjectPayload) : Except String Unit := do
    need ((← objectPayload v out ls r.1) == r.2) "ADD changes initial LOAD tail"
  let world (w : ProgramTableUse × List (Span × ObjectPayload)) : Except String Unit := do
    let (ls,_) ← activation v out w.1
    for r in w.2 do row ls r
  have norm : ((do for w in ds do world w) : Except String Unit) = .ok () := by
    apply Eq.trans _ h
    congr 2
    all_goals try funext ⟨a,b⟩ u
    all_goals try simp only [world,row,bind_assoc,pure_bind]
  have m := every world _ norm _ inMode
  obtain ⟨⟨ls,pht⟩,act,rest⟩ := bindOK m
  refine ⟨ls,pht,act,?_⟩
  intro s wanted inRead
  have read := every (row ls) _ rest _ inRead
  obtain ⟨got,observed,ok⟩ := bindOK read
  change need (got == wanted) _ = .ok () at ok
  unfold need at ok
  split at ok
  · rename_i eq
    exact observed.trans (congrArg Except.ok (eq_of_beq eq))
  · contradiction
end PublicAdd
