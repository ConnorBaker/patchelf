import Patchelf.Elf.ClassPlacement

namespace Patchelf.Elf.ClassView
private theorem mapM_pair {φ : α → Except String β} {a b : α} {out : List β}
    (read : [a,b].mapM φ = .ok out) :
    ∃ x y, φ a = .ok x ∧ φ b = .ok y ∧ out = [x,y] := by
  cases x : φ a <;> cases y : φ b <;>
    simp [List.mapM_cons,x,y,Bind.bind,Except.bind,pure,Except.pure] at read
  exact ⟨_,_,rfl,rfl,read.symm⟩

theorem phtOrigins_pair_iff (pht : Span) (layers : List LoadPages) (main opened : Option Nat) (a b : Nat) :
    phtOrigins pht layers [main,opened] = .ok [a,b] ↔
    phtOrigins pht layers [main] = .ok [a] ∧ phtOrigins pht layers [opened] = .ok [b] := by
  have each (elect : Option Nat → Except String Nat) :
      [main,opened].mapM elect = .ok [a,b] ↔
      [main].mapM elect = .ok [a] ∧ [opened].mapM elect = .ok [b] := by
    cases h₁ : elect main <;> cases h₂ : elect opened <;>
      simp [List.mapM_cons,h₁,h₂,Bind.bind,Except.bind,pure,Except.pure]
  exact each _

theorem View.i386ProgramRoles_pair (v : View) (bs : ByteArray) (layers : List LoadPages)
    {out : List Nat} (read : v.i386ProgramRoles bs layers = .ok out) :
    ∃ main opened, out = [main,opened] := by
  unfold i386ProgramRoles at read
  dsimp only at read
  generalize e : need _ _ = g at read
  cases g with
  | error => contradiction
  | ok u =>
    cases u
    simp only [Bind.bind,Except.bind] at read
    generalize h : phtOrigins _ _ _ = r at read
    cases r with
    | error => contradiction
    | ok values =>
      dsimp only at read
      generalize k : need _ _ = g at read
      cases g with
      | error => contradiction
      | ok u =>
        have eq := Except.ok.inj read
        unfold phtOrigins at h
        obtain ⟨x,y,_,_,place⟩ := mapM_pair h
        exact ⟨x,y,eq ▸ place⟩
end Patchelf.Elf.ClassView
