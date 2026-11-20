import RuntimePair
open Patchelf.Elf ClassView StoredNeeded NameWalk
open Patchelf.Research RoleOutcome CacheRoles

namespace CacheRoleMode
structure Item (old new : κ → List α → Except String (ForInStep (List α))) (L R : α → β) (i : κ) where
  left : α
  right : α
  before : ∀ a, old i a=.ok (.yield (a++[left]))
  after : ∀ a, new i a=.ok (.yield (a++[right]))
  agrees : L left=R right

structure Ordered (old new : κ → List α → Except String (ForInStep (List α))) (L R : α → β)
    (items : List κ) (a b : List α) where
  left : List α
  right : List α
  before : forIn items a old=.ok left
  after : forIn items b new=.ok right
  agrees : left.map L=right.map R

def gather {old new : κ → List α → Except String (ForInStep (List α))} {L R : α → β}
    (get : (i : κ) → Except String (Item old new L R i))
    (items : List κ) (a b : List α) (equal : a.map L=b.map R) :
    Except String (Ordered old new L R items a b) := do
  match items with
  | [] => return ⟨a,b,rfl,rfl,equal⟩
  | i :: is =>
    let p ← get i
    let w ← gather get is (a++[p.left]) (b++[p.right])
      (by rw [List.map_append,List.map_append,List.map_singleton,List.map_singleton,equal,p.agrees])
    return ⟨w.left,w.right,by rw [List.forIn_cons,p.before a]; exact w.before,
      by rw [List.forIn_cons,p.after b]; exact w.after,w.agrees⟩

abbrev fieldRole (f : Rs → PathStrings → β) (r : PathNameRole) := (r.symbols,f r.rows r.strings)
abbrev fieldWorld (f : Rs → PathStrings → β) (w : Nat × List PathNameRole) := (w.1,w.2.map (fieldRole f))

def pairedWorlds (force : Bool) (src text : ByteArray) (xs ys : Words) (v : View) (lx : Licensed src xs [])
    (ly : Licensed src ys []) (worlds : List World)
    (judge : (l : List LoadPages) → (i : Nat) → (r : RuntimeRead src xs v l i) → (t : RuntimeRead src ys v l i) →
        Except String (PLift (left text force r.rows r.refs=right t.rows t.refs))) :
    Except String (Ordered (worldStep v (emit src xs)) (worldStep v (emit src ys))
      (fieldWorld (left text force)) (fieldWorld right) worlds [] []) := do
  let eachWorld (w : World) := do
    let rows ← gather (old:=runtimeStep v (emit src xs) w.2.1) (new:=runtimeStep v (emit src ys) w.2.1)
      (L:=fieldRole (left text force)) (R:=fieldRole right) (fun i => do
        let p ← PairedRuntime.runtimePair src xs ys lx ly v w.2.1 i text force (judge _ _)
        return ⟨p.before,p.after,p.oldRead,p.newRead,p.effect⟩) w.2.2 [] [] rfl
    return (⟨(w.1,rows.left),(w.1,rows.right),fun _ => by simp only [worldStep,rows.before,bind,Except.bind,pure,Except.pure],
      fun _ => by simp only [worldStep,rows.after,bind,Except.bind,pure,Except.pure],
      by simp only [fieldWorld,rows.agrees]⟩ : Item (worldStep v (emit src xs)) (worldStep v (emit src ys))
        (fieldWorld (left text force)) (fieldWorld right) w)
  gather eachWorld worlds [] [] rfl
end CacheRoleMode
#print axioms CacheRoleMode.pairedWorlds
