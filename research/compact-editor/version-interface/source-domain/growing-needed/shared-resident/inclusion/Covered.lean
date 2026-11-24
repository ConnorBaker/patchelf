import Compared
open Editor Dynamic FileReading
namespace SharedComparison

theorem carries {src old new x} (admitted : Resident.certifiedWrites src old new = some x) :
    certifiedWrites src old new = some x := by
  obtain ⟨⟨⟨⟨resident,ws⟩,ht⟩,picked,eq⟩,before,path,read,found,roster,diff,head,cache⟩ := Wheel.oldTicket admitted
  obtain ⟨rfl,eqws⟩ := Prod.mk.inj eq
  obtain ⟨words,prior⟩ := x
  cases eqws
  have vf (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
  have aq {α : Type} {e : Except String α} {x} (h : e = .ok x) : Wheel.acquire e = some ⟨x,h⟩ := by
    simp [Wheel.acquire,witness_ok h,Except.toOption]
  delta certifiedWrites
  rw [picked]; dsimp only [bind,Option.bind]
  rw [vf _ rfl]; dsimp only
  rw [aq prior.1]; dsimp only
  rw [vf _ ⟨rfl,prior.2.1⟩]; dsimp only
  rw [aq read]; dsimp only
  rw [found]; dsimp only
  rw [vf _ ⟨roster,diff⟩]; dsimp only
  rw [vf _ head]; dsimp only
  rw [vf _ cache]; rfl

theorem existential {src old new x} (admitted : Resident.sourceFile src old new = some x) :
    sourceFile src old new = some x := by
  obtain ⟨ws,found,h⟩ := Option.map_eq_some_iff.mp admitted
  exact Option.map_eq_some_iff.mpr ⟨ws,carries found,h⟩

#print axioms carries
#print axioms existential
end SharedComparison
