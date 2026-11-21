import NineMode
open Patchelf Elf ClassView StoredNeeded MappedRequirements ModeVersions
namespace ModeNine
set_option linter.unusedSimpArgs false

private theorem bind_ok (a : Except String α) (k : α → Except String β) (b : β) :
    (a >>= k) = .ok b ↔ ∃ x, a=.ok x ∧ k x=.ok b := by cases a <;> simp [bind,Except.bind]

private theorem coords (v : View) (bs : ByteArray) (seen : readRole v bs l root=.ok r)
 (d : v.mappedDynamic bs l root=.ok (addr,rs)) (p : v.mappedPool bs l rs=.ok pool) :
 r.dynamic.2=rs ∧ r.pool=pool := by
  unfold readRole at seen
  rw [d] at seen
  change (do let q ← v.mappedPool bs l rs
             pure (Role.mk root (addr,rs) q (← refStrings q.2 rs) (← atRows v bs l rs q.2)
               (← MappedVersym.observeRows v bs l addr rs q.2) (← MappedDefinitions.atRows v bs l rs q.2))) = _ at seen
  rw [p] at seen
  dsimp only [bind,Except.bind] at seen
  change (do pure (Role.mk root (addr,rs) pool (← refStrings pool.2 rs) (← atRows v bs l rs pool.2)
    (← MappedVersym.observeRows v bs l addr rs pool.2) (← MappedDefinitions.atRows v bs l rs pool.2))) = _ at seen
  simp only [bind_ok,pure,Except.pure,Except.ok.injEq] at seen
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := seen
  exact ⟨rfl,rfl⟩

def atRole (req : Option (Nat×ByteArray)) (r : Role) := names req r.pool.2 r.dynamic.2
private abbrev EqName (req : Option (Nat×ByteArray)) (x y : Role) :=
 ∃ n, atRole req x=.ok n ∧ atRole none y=.ok n

def world (v : View) (bs : ByteArray) (req : Option (Nat×ByteArray)) (w : ModeVirtual.World) := (do
  let result ← (do
    let rs ← w.2.2.mapM (readRole v bs w.2.1)
    return (← rs.mapM (atRole req),rolesMeaning v.format rs []))
  return (w.1,result) : Except String _)

private theorem listMap (xs : List α) (f g : α → Except String β) (a b : β → Except String γ) (k : β → δ)
    (one : ∀ i : Fin xs.length, ∃ x y z, f xs[i]=.ok x ∧ g xs[i]=.ok y ∧ k x=k y ∧ a x=.ok z ∧ b y=.ok z) :
    ∃ as bs ns, xs.mapM f=.ok as ∧ xs.mapM g=.ok bs ∧ as.map k=bs.map k ∧
      as.mapM a=.ok ns ∧ bs.mapM b=.ok ns := by
  induction xs with
  | nil => exact ⟨[],[],[],rfl,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨p,q,n,hp,hq,eq,hn,hn'⟩ := one ⟨0,by simp⟩
    obtain ⟨ps,qs,ns,hps,hqs,eqs,hns,hns'⟩ := ih (fun i => one i.succ)
    change f x=.ok p at hp
    change g x=.ok q at hq
    exact ⟨p::ps,q::qs,n::ns,by rw [List.mapM_cons,hp,hps];rfl,by rw [List.mapM_cons,hq,hqs];rfl,
      by simp [eq,eqs],by rw [List.mapM_cons,hn,hns];rfl,by rw [List.mapM_cons,hn',hns'];rfl⟩

def worldPair (s : ModeWitness.Scene src text t) (cap : ModeVirtual.Reading s) (mode : t=15 ∨ t=29)
    (i : Fin cap.worlds.length) : Except String (PLift (∃ z,
      world s.v src (some (t,text)) cap.worlds[i]=.ok z ∧
      world s.v (emit src s.ws) none cap.worlds[i]=.ok z)) := do
  let w := cap.worlds[i]
  let left := readRole s.v src w.2.1
  let right := readRole s.v (emit src s.ws) w.2.1
  let P := fun j : Fin w.2.2.length => ∃ x y z, left w.2.2[j]=.ok x ∧ right w.2.2[j]=.ok y ∧
    roleKey s.v.format x=roleKey s.v.format y ∧ atRole (some (t,text)) x=.ok z ∧ atRole none y=.ok z
  let ⟨each⟩ ← allReads (P:=P) (List.finRange w.2.2.length) (fun j _ => do
    let r := cap.each i j
    let ⟨(x,y),hx,hy,key⟩ ← ModeVersions.role s cap r mode
    let ⟨n,ho,hf⟩ ← namesPair text (r.pool.bytes src) r.oldRows mode
    let ox := coords s.v src hx r.originalDynamic r.originalPool
    let oy := coords s.v _ hy r.dynamic r.strings
    return ⟨⟨x,y,n,hx,hy,key,by unfold atRole; rw [ox.1,ox.2]; exact ho,
      by unfold atRole; rw [oy.1,oy.2,r.shape]; exact hf⟩⟩)
  return ⟨by
    obtain ⟨a,b,n,xa,xb,key,no,nf⟩ := listMap w.2.2 left right _ _ (roleKey s.v.format)
      (fun j => each j (List.mem_finRange j))
    have sem : rolesMeaning s.v.format a [] = rolesMeaning s.v.format b [] := congrArg Prod.snd (group_eq s.v.format key)
    refine ⟨(w.1,n,rolesMeaning s.v.format a []),?_,?_⟩
    · change world s.v _ _ w=_
      simp only [world,←show left=readRole s.v src w.2.1 from rfl,xa,bind,Except.bind,pure,Except.pure,no] <;> rfl
    · change world s.v _ _ w=_
      simp only [world,←show right=readRole s.v (emit src s.ws) w.2.1 from rfl,xb,bind,Except.bind,pure,Except.pure,nf,←sem] <;> rfl⟩
end ModeNine
