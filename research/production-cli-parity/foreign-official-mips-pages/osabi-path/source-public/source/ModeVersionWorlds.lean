import ModeVersionRole
open Patchelf Elf ClassView StoredNeeded MappedRequirements Fields.VersionGrowth
namespace ModeVersions
/-- Pair successful reads by occurrence, retaining the order and multiplicity
of origins even when two positions select the same address. -/
private def pairs (f g : α → Except String β) (key : β → γ) :
    (xs : List α) → ((i : Fin xs.length) → Except String {p : β×β //
      f xs[i]=.ok p.1 ∧ g xs[i]=.ok p.2 ∧ key p.1=key p.2}) →
    Except String {p : List β × List β // xs.mapM f=.ok p.1 ∧ xs.mapM g=.ok p.2 ∧ p.1.map key=p.2.map key}
  | [],_ => return ⟨([],[]),rfl,rfl,rfl⟩
  | x::xs,one => do
    let ⟨(a,b),ha,hb,k⟩ ← one ⟨0,by simp⟩
    let ⟨(as,bs),has,hbs,ks⟩ ← pairs f g key xs (fun i => one i.succ)
    return ⟨(a::as,b::bs),by rw [List.mapM_cons,show f x=.ok a from ha,has];rfl,by rw [List.mapM_cons,show g x=.ok b from hb,hbs];rfl,
      by simp only [List.map_cons,k,ks]⟩

def world (v : View) (bs : ByteArray) (w : ModeVirtual.World) := (do
  let value ← (do let roles ← w.2.2.mapM (readRole v bs w.2.1)
                  return (roles.map (fun (r : Role) => r.strings.filter fun (t,_) => !pathTag t),rolesMeaning v.format roles []))
  return (w.1,value) : Except String _)

def mapped (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s) (mode : tag=15 ∨ tag=29) :
    Except String {vals // cap.worlds.mapM (world s.v src)=.ok vals ∧
      cap.worlds.mapM (world s.v (emit src s.ws))=.ok vals} := do
  let f := world s.v src
  let g := world s.v (emit src s.ws)
  let one (i : Fin cap.worlds.length) : Except String {p : _ × _ // f cap.worlds[i]=.ok p.1 ∧ g cap.worlds[i]=.ok p.2 ∧ id p.1=id p.2} := do
    let w := cap.worlds[i]
    let ⟨(old,new_),a,b,k⟩ ← pairs (readRole s.v src w.2.1) (readRole s.v (emit src s.ws) w.2.1)
      (roleKey s.v.format) w.2.2 (fun j => role s.toScene cap.reading (cap.each i j) mode)
    let project := fun (rs : List Role) => (w.1,rs.map (fun r => r.strings.filter fun (t,_) => !pathTag t),rolesMeaning s.v.format rs [])
    return ⟨(project old,project new_),by change world s.v src w=_; simp [world,a,bind,Except.bind];rfl,
      by change world s.v (emit src s.ws) w=_; simp [world,b,bind,Except.bind];rfl,
      congrArg (fun x => (w.1,x)) (group_eq s.v.format k)⟩
  let ⟨(xs,ys),before,after,eq⟩ ← pairs f g id cap.worlds one
  have same : xs=ys := by simpa using eq
  return ⟨xs,before,same ▸ after⟩
end ModeVersions
