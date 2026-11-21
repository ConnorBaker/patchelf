import NineLinked
import NineWorld
import LinkedVersions
open Patchelf Elf ClassView StoredNeeded ModeVersions
namespace ModeNine

private theorem mapM_pair (xs : List α) (f g : α → Except String β)
    (h : ∀ i : Fin xs.length, ∃ v, f xs[i]=.ok v ∧ g xs[i]=.ok v) :
    ∃ vs, xs.mapM f=.ok vs ∧ xs.mapM g=.ok vs := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,a,b⟩ := h ⟨0,by simp⟩
    obtain ⟨ys,c,d⟩ := ih (fun i => h i.succ)
    change f x=.ok y at a
    change g x=.ok y at b
    exact ⟨y::ys,by rw [List.mapM_cons,a,c];rfl,by rw [List.mapM_cons,b,d];rfl⟩

private theorem interpret (v : View) (bs : ByteArray) (ws : List ModeVirtual.World)
    (fresh : view bs=.ok v) (secs : PathVersionNeeds.sections bs v=.ok ds)
    (worlds : phtWorlds v (fun i => v.format.field bs v.format.program (v.phBase i)) .both=.ok ws)
    (read : ws.mapM (world v bs req)=.ok values) (active : linkedNames v bs req=.ok ns)
    (res : namedResidual v bs=.ok tail) :
    mipsGrowthVersions bs req=.ok (ds,values,(ns,tail)) := by
  unfold mipsGrowthVersions mipsVersionRead
  simp only [Id.run,fresh,secs,View.worldValues,worlds,bind,Except.bind]
  change (do let ys ← ws.mapM (world v bs req)
             let dy ← v.section bs ".dynamic"
             let po ← v.section bs ".dynstr"
             let tt ← (do
               let n ← names req (po.file.bytes bs) (← v.format.rows bs dy.file)
               return (n,← mipsPathResidual v bs dy po))
             pure (ds,ys,tt))=_
  rw [read]
  unfold linkedNames at active
  unfold namedResidual at res
  cases h : v.section bs ".dynamic" <;> cases p : v.section bs ".dynstr" <;>
    simp only [h,p,bind,Except.bind] at active res ⊢ <;> try contradiction
  cases rows : v.format.rows bs _ <;> simp only [rows] at active ⊢ <;> try contradiction
  rw [active,res];rfl

def versions (s : ModeWitness.Scene src text t) (cap : ModeVirtual.Reading s) (mode : t=15 ∨ t=29) :
    Except String (PLift (∃ vals, mipsGrowthVersions src (some (t,text))=.ok vals ∧
      mipsGrowthVersions (emit src s.ws) none=.ok vals)) := do
  let ⟨_,sa,sb⟩ ← linked s cap
  let ⟨_,a,b⟩ ← linkedPair s mode
  let ⟨_,c,d⟩ ← residual s
  let ⟨each⟩ ← allReads (List.finRange cap.worlds.length) (fun i _ => worldPair s cap mode i)
  return ⟨by
    obtain ⟨vs,old,new_⟩ := mapM_pair cap.worlds _ _ (fun i => each i (List.mem_finRange i))
    exact ⟨_,interpret s.v src _ s.seen sa cap.original old a c,
      interpret s.v _ _ cap.freshView sb cap.freshWorlds new_ b d⟩⟩
end ModeNine
#print axioms ModeNine.versions
