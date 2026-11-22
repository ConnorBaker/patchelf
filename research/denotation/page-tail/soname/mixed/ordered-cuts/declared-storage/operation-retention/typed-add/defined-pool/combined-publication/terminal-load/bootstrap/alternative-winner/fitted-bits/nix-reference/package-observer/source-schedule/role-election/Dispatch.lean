import NameCore
import SectionRun
import MappedBody
open Patchelf Elf ClassView FixedOrigin.GrowingNames
namespace StoredDispatch
abbrev E := Except String
def elections (v : View) (f : Format) (b : ByteArray) :=
  activeWorlds v (fun i => f.field b f.program (v.phBase i)) .both
def appendM (xs : List α) (f : α → E β) (acc : List β := []) : E (List β) :=
  forIn xs acc fun x ys => do return .yield (ys ++ [← f x])
def inWorld (v : View) (f : Format) (b : ByteArray) (one : Nat × List (List LoadPages × Nat)) : E (Nat × List PathNameRole) := do
  let roles ← appendM one.2 fun (ls,n) => StoredMeaning.mappedRole v f b ls n
  return (one.1,roles)
def readWorlds (v : View) (f : Format) (b : ByteArray) : E (List (Nat × List PathNameRole)) := do
  if v.segments.any (·.kind == 2) then
    appendM (← elections v f b) (inWorld v f b)
  else pure []
def fields (v : View) (f : Format) (b : ByteArray) : E (Option PathNameSource) := do
  let sections ← StoredSections.run v f b
  let worlds ← readWorlds v f b
  return some ⟨v,sections.2,sections.1,worlds⟩

private theorem okbind (a : α) (g : α → E β) : (Except.ok a >>= g) = g a := rfl

theorem exactCore (v : View) (f : Format) (b : ByteArray) :
    core v f b.size (actual v f b) = fields v f b := by
  unfold core actual fields StoredSections.run StoredSections.step StoredSections.area
  simp only [pure_bind]
  congr 1
  funext st
  unfold readWorlds elections
  split <;> simp only [appendM,inWorld,bind_assoc,pure_bind]
  · congr 1
    funext ww
    congr 1
    congr 1
    funext w acc
    congr 1
    congr 1
    funext x rs
    simp only [StoredMeaning.mappedRole,StoredMeaning.roleGroups,StoredMeaning.groupLoop,StoredMeaning.groupRead,
      StoredMeaning.bounds,bind_assoc,pure_bind]
    congr 1
    funext dyn
    cases h : (v.dynamicExtents b x.2)[0]? with
    | none => rfl
    | some e =>
      simp only [okbind,bind_assoc,pure_bind]
      congr 1
      funext pool
      split <;> simp only [bind_assoc,pure_bind] <;> try rfl
      congr 1
      funext sym
      congr 1
      funext c
      split <;> simp only [bind_assoc,pure_bind]
      all_goals rfl
end StoredDispatch
