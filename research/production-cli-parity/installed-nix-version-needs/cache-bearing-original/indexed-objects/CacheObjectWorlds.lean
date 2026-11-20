import CacheObjectRoles
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace CacheObject

theorem mapM_across (xs : List α) (ys zs : List β) (key : β → κ) (f : α → Except String γ)
    (g : β → Except String δ) (action : γ → δ) (len : xs.length = ys.length)
    (keys : zs.map key = ys.map key)
    (steps : ∀ pair ∈ xs.zip ys, ∀ z, key z = key pair.2 → g z = (f pair.1).map action) :
    zs.mapM g = (xs.mapM f).map (List.map action) := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp_all <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      cases zs with
      | nil => simp at keys
      | cons z zs =>
        simp only [List.length_cons,Nat.succ.injEq] at len
        simp only [List.map_cons,List.cons.injEq] at keys
        have head := steps (x,y) (by simp) z keys.1
        have tail := ih ys zs len keys.2 (fun p hp => steps p (by simp [hp]))
        simp only [List.mapM_cons,head,tail]
        cases f x <;> cases xs.mapM f <;> rfl

abbrev World := Nat × List PathNameRole
def readWorld (src : ByteArray) (s : PathNameSource) (os : List ObjectLocation) (w : World) := do
  return (w.1,←w.2.mapM (values src s os))
def worldKey (w : World) := (w.1,w.2.map objectKey)
def shiftWorld (n : Nat) (w : Nat × List PairValues) := (w.1,w.2.map (shiftPair n))
def Frame (src : ByteArray) (ws : Words) (s : PathNameSource) (v : View) (os : List ObjectLocation) (x y : World) : Prop :=
  x.1 = y.1 ∧ x.2.length = y.2.length ∧ ∀ p ∈ x.2.zip y.2, Nonempty (RolePlan src ws s v os p.1 p.2)

def worldPlan (src : ByteArray) (ws : Words) (s : PathNameSource) (v : View) (os : List ObjectLocation)
    (one : (a : Span) → Except String (PLift (physical src ws a))) (x y : World) :
    Except String (PLift (Frame src ws s v os x y)) := do
  if h : x.1 = y.1 ∧ x.2.length = y.2.length then
    let ⟨rs⟩ ← allFacts (P := fun p => Nonempty (RolePlan src ws s v os p.1 p.2)) (fun p => do
      let r ← rolePlan src ws s v os p.1 p.2 one
      return ⟨⟨r⟩⟩) (x.2.zip y.2)
    return ⟨h.1,h.2,rs⟩
  else throw "projected object world cardinality or page differs"

theorem world_eq (n : Nat) (t : PathNameSource) (format : t.view.format = s.view.format)
    (h : Frame src ws s t.view os x y) (key : worldKey z = worldKey y)
    (files : ∀ o ∈ os, ∀ a, o.file = some a → physical src ws a) :
    readWorld (emit src ws) t (os.map (relocate n)) z = (readWorld src s os x).map (shiftWorld n) := by
  obtain ⟨page,length,frames⟩ := h
  obtain ⟨pg,keys⟩ := Prod.mk.inj key
  have inner := mapM_across x.2 y.2 z.2 objectKey (values src s os)
    (values (emit src ws) t (os.map (relocate n))) (shiftPair n) length keys
    (fun p hp next k => (frames p hp).elim (fun f => f.compare format k n files))
  unfold readWorld
  rw [inner,pg,← page]
  cases x.2.mapM (values src s os) <;> rfl

end CacheObject
