import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace CacheVersions

/-- Two observers in sequence: the demand is input to import resolution. -/
structure Pair (source target : Except String δ) (left right : δ → Except String ι) where
  demand : δ
  before : source = .ok demand
  after : target = .ok demand
  imports : ι
  beforeImports : left demand = .ok imports
  afterImports : right demand = .ok imports

def pairedList {α β δ ι : Type}
    (a : α → Except String δ) (b : β → Except String δ)
    (f : α → δ → Except String ι) (g : β → δ → Except String ι)
    (one : ∀ x y, Except String (Pair (a x) (b y) (f x) (g y))) :
    (xs : List α) → (ys : List β) → Except String
      (Pair (xs.mapM a) (ys.mapM b) (fun ds => (xs.zip ds).mapM (Function.uncurry f))
        (fun ds => (ys.zip ds).mapM (Function.uncurry g)))
  | [], [] => pure ⟨[],rfl,rfl,[],rfl,rfl⟩
  | x::xs,y::ys => do
    let p ← one x y
    let ps ← pairedList a b f g one xs ys
    return ⟨p.demand :: ps.demand, by simp [p.before,ps.before] <;> rfl,
      by simp [p.after,ps.after] <;> rfl,p.imports :: ps.imports,
      by simp [Function.uncurry,p.beforeImports,ps.beforeImports] <;> rfl,
      by simp [Function.uncurry,p.afterImports,ps.afterImports] <;> rfl⟩
  | _, _ => .error "cache erasure changed the number of selected version roles"

abbrev World := Nat × List PathNameRole
abbrev Requirements := Nat × List (List Demand)
def worldRead (src : ByteArray) (v : View) (w : World) : Except String Requirements := do
  return (w.1,← w.2.mapM (role src v))
def worldImports (src : ByteArray) (v : View) (w : World) (d : Requirements) :
    Except String (Nat × List Imports) := do
  return (w.1,← (w.2.zip d.2).mapM fun (r,req) => roleImports src v r req)

abbrev RolePair (src dst : ByteArray) (s t : PathNameSource) (x y : PathNameRole) :=
  Pair (role src s.view x) (role dst t.view y)
    (fun ds => roleImports src s.view x ds) (fun ds => roleImports dst t.view y ds)

private theorem tagged (k : κ) {a : Except String α} (h : a = .ok b) :
    (do return (k,← a)) = (Except.ok (k,b) : Except String _) := by rw [h]; rfl

def pairWorld (src dst : ByteArray) (s t : PathNameSource)
    (one : ∀ x y, Except String (RolePair src dst s t x y)) (x y : World) :
    Except String (Pair (worldRead src s.view x) (worldRead dst t.view y)
      (worldImports src s.view x) (worldImports dst t.view y)) := do
  if same : x.1 = y.1 then
    let p ← pairedList _ _ _ _ one x.2 y.2
    return ⟨(x.1,p.demand),tagged _ p.before,by rw [same]; exact tagged _ p.after,
      (x.1,p.imports),tagged _ p.beforeImports,by rw [same]; exact tagged _ p.afterImports⟩
  throw "cache erasure changed the version world page size"

abbrev Readings (src dst : ByteArray) (s t : PathNameSource) :=
  Pair (atSource src s) (atSource dst t) (importsAt src s ·) (importsAt dst t ·)

def readings (src dst : ByteArray) (s t : PathNameSource)
    (linked : {d // sections src s.view = .ok d ∧ sections dst t.view = .ok d})
    (one : ∀ x y, Except String (RolePair src dst s t x y)) :
    Except String (Readings src dst s t) := do
  let ⟨ds,left,right⟩ := linked
  let p ← pairedList _ _ _ _ (pairWorld src dst s t one) s.worlds t.worlds
  return ⟨(ds,p.demand),by unfold atSource; rw [left]; exact tagged _ p.before,
    by unfold atSource; rw [right]; exact tagged _ p.after,
    p.imports,p.beforeImports,p.afterImports⟩

#print axioms readings
end CacheVersions
