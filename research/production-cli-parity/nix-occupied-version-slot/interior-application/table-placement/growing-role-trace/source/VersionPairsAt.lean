import VersionPairs
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace CacheVersions
def pairedAt {α β δ ι : Type}
    (a : α → Except String δ) (b : β → Except String δ)
    (f : α → δ → Except String ι) (g : β → δ → Except String ι) :
    (xs : List α) → (ys : List β) →
    ((i : Nat) → (l : i < xs.length) → (r : i < ys.length) →
      Except String (Pair (a xs[i]) (b ys[i]) (f xs[i]) (g ys[i]))) →
    Except String (Pair (xs.mapM a) (ys.mapM b) (fun ds => (xs.zip ds).mapM (Function.uncurry f))
        (fun ds => (ys.zip ds).mapM (Function.uncurry g)))
  | [],[],_ => pure ⟨[],rfl,rfl,[],rfl,rfl⟩
  | x::xs,y::ys,one => do
    let p : Pair (a x) (b y) (f x) (g y) ← one 0 (by simp) (by simp)
    let ps ← pairedAt a b f g xs ys (fun i l r => one (i+1) (by simpa using l) (by simpa using r))
    return ⟨p.demand :: ps.demand, by simp [p.before,ps.before] <;> rfl,
      by simp [p.after,ps.after] <;> rfl,p.imports :: ps.imports,
      by simp [Function.uncurry,p.beforeImports,ps.beforeImports] <;> rfl,
      by simp [Function.uncurry,p.afterImports,ps.afterImports] <;> rfl⟩
  | _,_,_ => throw "different number of elected GNU version roles"

private theorem tagged' (k : κ) {a : Except String α} (h : a = .ok b) :
    (do return (k,← a)) = .ok (k,b) := by rw [h]; rfl

abbrev At (x y : World) (one : PathNameRole → PathNameRole → Type) :=
  (j : Nat) → (l : j < x.2.length) → (r : j < y.2.length) → Except String (one x.2[j] y.2[j])

def worldAt (src dst : ByteArray) (s t : PathNameSource) (x y : World)
    (one : At x y (RolePair src dst s t)) :
    Except String (Pair (worldRead src s.view x) (worldRead dst t.view y)
      (worldImports src s.view x) (worldImports dst t.view y)) := do
  if same : x.1 = y.1 then
    let p ← pairedAt (role src s.view) (role dst t.view) (roleImports src s.view) (roleImports dst t.view) x.2 y.2 one
    return ⟨(x.1,p.demand),tagged' _ p.before,by rw [same]; exact tagged' _ p.after,
      (x.1,p.imports),tagged' _ p.beforeImports,by rw [same]; exact tagged' _ p.afterImports⟩
  throw "different GNU version page worlds"

def readingsAt (src dst : ByteArray) (s t : PathNameSource)
    (linked : {d // sections src s.view = .ok d ∧ sections dst t.view = .ok d})
    (one : (i : Nat) → (l : i < s.worlds.length) → (r : i < t.worlds.length) →
      At s.worlds[i] t.worlds[i] (RolePair src dst s t)) : Except String (Readings src dst s t) := do
  let ⟨ds,left,right⟩ := linked
  let p ← pairedAt _ _ _ _ s.worlds t.worlds (fun i l r => worldAt src dst s t _ _ (one i l r))
  return ⟨(ds,p.demand),by unfold atSource; rw [left]; exact tagged' _ p.before,
    by unfold atSource; rw [right]; exact tagged' _ p.after,p.imports,p.beforeImports,p.afterImports⟩
end CacheVersions
#print axioms CacheVersions.readingsAt
