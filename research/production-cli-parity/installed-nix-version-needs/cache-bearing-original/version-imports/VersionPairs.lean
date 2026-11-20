import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace CacheVersions

/-- Two observers in sequence: the declaration is input to import resolution. -/
structure Pair (before after : Except String δ) (left right : δ → Except String ι) where
  declaration : δ
  original : before = .ok declaration
  fresh : after = .ok declaration
  bindings : ι
  originalBindings : left declaration = .ok bindings
  freshBindings : right declaration = .ok bindings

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
    return ⟨p.declaration :: ps.declaration, by simp [p.original,ps.original] <;> rfl,
      by simp [p.fresh,ps.fresh] <;> rfl,p.bindings :: ps.bindings,
      by simp [Function.uncurry,p.originalBindings,ps.originalBindings] <;> rfl,
      by simp [Function.uncurry,p.freshBindings,ps.freshBindings] <;> rfl⟩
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

def pairWorld (src dst : ByteArray) (s t : PathNameSource)
    (one : ∀ x y, Except String (RolePair src dst s t x y)) (x y : World) :
    Except String (Pair (worldRead src s.view x) (worldRead dst t.view y)
      (worldImports src s.view x) (worldImports dst t.view y)) := do
  if page : x.1 = y.1 then
    let p ← pairedList _ _ _ _ one x.2 y.2
    return ⟨(x.1,p.declaration),by simp [worldRead,p.original,bind,Except.bind,pure,Except.pure],
      by simp [worldRead,p.fresh,page,bind,Except.bind,pure,Except.pure],(x.1,p.bindings),
      congrArg (fun m : Except String _ => do return (x.1,← m)) p.originalBindings,
      by rw [page]; exact congrArg (fun m : Except String _ => do return (y.1,← m)) p.freshBindings⟩
  throw "cache erasure changed the version world page size"

structure Readings (src dst : ByteArray) (s t : PathNameSource) where
  demand : Meaning
  before : atSource src s = .ok demand
  after : atSource dst t = .ok demand
  imports : List (Nat × List Imports)
  beforeImports : importsAt src s demand = .ok imports
  afterImports : importsAt dst t demand = .ok imports

def readings (src dst : ByteArray) (s t : PathNameSource)
    (linked : {d // sections src s.view = .ok d ∧ sections dst t.view = .ok d})
    (one : ∀ x y, Except String (RolePair src dst s t x y)) :
    Except String (Readings src dst s t) := do
  let ⟨ds,left,right⟩ := linked
  let p ← pairedList _ _ _ _ (pairWorld src dst s t one) s.worlds t.worlds
  return ⟨(ds,p.declaration),by
      unfold atSource
      rw [left]
      exact congrArg (fun m : Except String _ => do return (ds, ← m)) p.original,
    by
      unfold atSource
      rw [right]
      exact congrArg (fun m : Except String _ => do return (ds, ← m)) p.fresh,
    p.bindings,p.originalBindings,p.freshBindings⟩

#print axioms readings
end CacheVersions
