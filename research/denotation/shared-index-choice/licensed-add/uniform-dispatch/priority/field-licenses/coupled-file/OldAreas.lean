import Anchored
open Patchelf Elf ClassView StoredNeeded EarlierRoot BootstrapPrefix

namespace CoupledAdd
attribute [local instance] ClassView.byteArrayLawfulBEq
private abbrev E := Except String
private abbrev Paired (l r : E α) := {v // l = .ok v ∧ r = .ok v}

private def pairedMap (xs : List α) (f g : α → E β)
    (pair : ∀ x, E (Paired (f x) (g x))) : E (Paired (xs.mapM f) (xs.mapM g)) := do
  match xs with
  | [] => return ⟨[],rfl,rfl⟩
  | x::rest =>
    let ⟨y,l,r⟩ ← pair x
    let ⟨ys,ls,rs⟩ ← pairedMap rest f g pair
    return ⟨y::ys,by simp [List.mapM_cons,l,ls,pure,bind,Except.bind,Except.pure],
      by simp [List.mapM_cons,r,rs,pure,bind,Except.bind,Except.pure]⟩

private abbrev ret {α β} (a : α) (x : E β) : E (α × β) := do return (a,← x)

private def pairedRet (k : α) {l r : E β} (p : E (Paired l r)) : E (Paired (ret k l) (ret k r)) := do
  let ⟨x,f,g⟩ ← p
  return ⟨(k,x),by simp [ret,f,pure,bind,Except.bind,Except.pure],
    by simp [ret,g,pure,bind,Except.bind,Except.pure]⟩

/-- Original physical backing of the three elected areas in every source activation. -/
def retains (q : Offer src text) (areas : List Span) :
    E (PLift ((do return (← observed src areas) == (← observed (emit src q.ws) areas)).toOption = some true)) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨worlds,hw⟩ ← marked (active v src)
  let ⟨eq⟩ ← needProof (worlds=q.uses) "selected LOAD activations differ"
  let run := fun (v : View) (b : ByteArray) (a : List LoadPages × Nat) =>
    areas.mapM (fun s => v.runtimeBytes (some a.1) b s.pos s.len)
  let members := fun (v : View) (b : ByteArray) (w : Nat × List (List LoadPages × Nat)) =>
    w.2.mapM (fun a => ret a.2 (run v b a))
  let ⟨out,old,new⟩ ← pairedMap worlds (fun w => ret w.1 (members v src w))
      (fun w => ret w.1 (members q.vf (emit src q.ws) w)) fun w =>
    pairedRet w.1 <| pairedMap w.2 _ _ fun a =>
      pairedRet a.2 <| pairedMap areas _ _ fun s => do
        let ⟨sp,h⟩ ← marked (v.runtimeOrigin (some a.1) src s.pos s.len)
        let ⟨allowed⟩ ← needProof (Licensed src q.ws [sp]) "selected loaded region changes"
        return ⟨sp.bytes src,by simp [View.runtimeBytes,h,pure,Except.pure],
          sameBytes v q.vf h allowed⟩
  have left : observed src areas=.ok out := by
    unfold observed
    rw [hv]; simp only [bind,Except.bind]
    change (active v src >>= _) = _
    rw [hw]; exact old
  have right : observed (emit src q.ws) areas=.ok out := by
    unfold observed
    rw [q.interpreted]; simp only [bind,Except.bind]
    change (active q.vf (emit src q.ws) >>= _) = _
    rw [q.activated,← eq]; exact new
  return ⟨by simp [left,right,bind,Except.bind,pure,Except.pure,Except.toOption]⟩
end CoupledAdd
