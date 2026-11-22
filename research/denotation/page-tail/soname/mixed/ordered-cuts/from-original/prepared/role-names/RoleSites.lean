import SourceNames
open Patchelf Elf ClassView MappedPathSet I386Image PoolSource
namespace OrdinaryImage
def roles (f : PathStrings → PathRoleValue (Option ByteArray)) (s : PathNameSource) :=
  (s.linked.map (fun r => f r.strings), s.worlds.map fun (p,rs) => (p,rs.map fun (r : PathNameRole) => f r.strings))
end OrdinaryImage
namespace OrdinaryNames
def pair {α β γ : Type} (xs : List α) (ys : List β) (f : α → γ) (g : β → γ)
    (admit : ∀ a ∈ xs, ∀ b ∈ ys, E (PLift (g b=f a))) : E (PLift (ys.map g=xs.map f)) := do
  match xs,ys with
  | [], [] => return ⟨rfl⟩
  | a::as, b::bs =>
    let ⟨h⟩ ← admit a (by simp) b (by simp)
    let ⟨rest⟩ ← pair as bs f g (fun x hx y hy => admit x (by simp [hx]) y (by simp [hy]))
    return ⟨by simp [h,rest]⟩
  | _,_ => throw "original and projected rosters differ in length"

def requested (raw : ByteArray) (xs : PathStrings) :=
  (observePathRole xs).setPath 29 (some raw) raw.isEmpty

def sites (raw : ByteArray) (old fresh : PathNameSource) (tr : Traced fresh) :
    E (PLift (OrdinaryImage.roles observePathRole fresh=OrdinaryImage.roles (requested raw) old)) := do
  let lhs := fun (r : PathNameRole) => requested raw r.strings
  let rhs := fun (r : PathNameRole) => observePathRole r.strings
  let ⟨links⟩ ← pair old.linked.toList fresh.linked.toList lhs rhs
    (fun a _ b hb => role b (lhs a) (tr.1 _ (by simpa using hb)))
  let l := fun (w : Nat × List PathNameRole) => (w.1,w.2.map lhs)
  let r := fun (w : Nat × List PathNameRole) => (w.1,w.2.map rhs)
  let ⟨worlds⟩ ← pair old.worlds fresh.worlds l r fun a _ b hb => do
    let ⟨page⟩ ← demand (b.1=a.1) "original and projected page keys differ"
    let ⟨rs⟩ ← pair a.2 b.2 lhs rhs (fun x _ y hy => role y (lhs x) (tr.2 _ hb _ hy))
    return ⟨Prod.ext page rs⟩
  have linked : fresh.linked.map rhs=old.linked.map lhs := Array.toList_inj.mp (by simpa using links)
  return ⟨Prod.ext linked worlds⟩

def fromOriginal (r : Moved.Image src) (raw : ByteArray) (t : PathNameSource)
    (seen : pathNameSource r.clean=.ok (some t)) :=
  sites raw r.before t (traced r.clean _ seen t rfl)
end OrdinaryNames
#print axioms OrdinaryNames.fromOriginal
