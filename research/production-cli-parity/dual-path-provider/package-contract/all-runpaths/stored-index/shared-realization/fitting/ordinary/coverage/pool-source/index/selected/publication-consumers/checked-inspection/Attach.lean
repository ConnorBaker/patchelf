import Certified
open Patchelf Patchelf.Elf ClassView MappedPathSet Certified
namespace InspectReview

abbrev attachE {ε α : Type} (r : Except ε α) : Except ε {x // r = .ok x} :=
  MonadAttach.attach (m := ExceptT ε Id) r

theorem agrees (r : Except String α) : attachE r = StoredNeeded.marked r := by cases r <;> rfl

def markedInspect (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty := false) : Except String (Checked src s text force presentEmpty) := do
  need (hasRequestRole s text) "no acquired DYNAMIC for requested path"
  let ⟨some t,read⟩ ← StoredNeeded.marked (pathNameSource out) | throw "missing emitted path/name roles"
  let ⟨(),h⟩ ← StoredNeeded.marked (accepted src s t text force out presentEmpty)
  return ⟨out,t,read,h⟩

def coreInspect (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty := false) : Except String (Checked src s text force presentEmpty) := do
  need (hasRequestRole s text) "no acquired DYNAMIC for requested path"
  let ⟨some t,read⟩ ← attachE (pathNameSource out) | throw "missing emitted path/name roles"
  let ⟨(),h⟩ ← attachE (accepted src s t text force out presentEmpty)
  return ⟨out,t,read,h⟩

private theorem bad {x : Except String α} (h : x = .error e) :
    StoredNeeded.marked x = .error e := by cases h; rfl
private theorem good {x : Except String α} (h : x = .ok v) :
    StoredNeeded.marked x = .ok ⟨v,h⟩ := by cases h; rfl

attribute [local irreducible] need pathNameSource accepted in
theorem matched (src s text force out empty) :
    markedInspect src s text force out empty = inspect src s text force out empty := by
  unfold markedInspect inspect
  congr 1
  funext _
  symm
  split <;> rename_i seen
  · rw [bad seen]; rfl
  · rw [good seen]; rfl
  · rw [good seen]
    simp only [bind,Except.bind]
    split <;> rename_i ok
    · rw [bad ok]
    · rw [good ok]; rfl


theorem sameFun {α : Type} : @attachE String α = @StoredNeeded.marked α := funext agrees

theorem core_eq_marked (src s text force out presentEmpty) :
    coreInspect src s text force out presentEmpty = markedInspect src s text force out presentEmpty := by
  unfold coreInspect
  rw [sameFun,sameFun]
  rfl

#print axioms agrees
#print axioms matched
#print axioms core_eq_marked
end InspectReview
