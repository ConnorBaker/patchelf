import SonameFile
import RemoveSource

open Editor Header Dynamic FileReading CommandLaw
open OrderedNames

namespace WheelProvider
private abbrev paths (ns : Names) := ns.filter (fun r => r.1 == 15 || r.1 == 29)
def Result (src : ByteArray) (name : String) (steps : Writes × Writes) : Prop :=
  let mid := emit src steps.1
  let out := emit mid steps.2
  Wheel.Delivered src mid (OrderedNames.setName name.toUTF8) ∧ Removed mid out true [] ∧
    (∃ os, PathRemoval.objectValues src = .ok os ∧ PathRemoval.objectValues out = .ok os) ∧ Named out name.toUTF8 ∧
    (∃ ns, pathNames? out = .ok (some ns) ∧ paths ns = []) ∧
    ∃ original, soname src = .ok original ∧ OrderedNames.FileResult src out name original true

private def removal (mid name : ByteArray) (ns : Names) (before : pathNames? mid = .ok (some ns)) (hn : Named mid name)
    (cache : cacheMarker mid = false) :
    Option {ws : Writes // let out := emit mid ws
      remove mid true [] = .ok out ∧ PathRemoval.objectValues mid = PathRemoval.objectValues out ∧ Named out name ∧ ∃ ns, pathNames? out = .ok (some ns) ∧ paths ns = []} := do
  if noPath : paths ns = [] then
    let ⟨es,he⟩ ← Wheel.acquire (entryValues mid)
    let ⟨rs,hr⟩ ← Wheel.acquire (observe mid)
    let ⟨keep,refs⟩ ← verified (es.all (keepEntry true []) = true ∧ rs.all (keepName true []) = true)
    return ⟨[],remove_absent he hr (List.all_eq_true.mp keep) (List.all_eq_true.mp refs) (Or.inr cache),rfl,hn,ns,before,noPath⟩
  let ⟨plan,objects⟩ ← PathRemoval.retained mid
  let ws := [(plan.atOffset,plan.bytes)]
  let ⟨v,geom⟩ ← Wheel.predicted mid ws
  let ⟨after⟩ ← namedAfter mid ws v geom name
  return ⟨ws,plan.result,objects,after,plan.named⟩

def construct (src : ByteArray) (name : String) : Option {s : Writes × Writes // Result src name s} := do
  let ⟨(ws,_),delivered,orig,prior,named,linked,_⟩ ← OrderedNames.sonameFile src name
  let mid := emit src ws
  let ⟨(),head⟩ ← Wheel.acquire (Header.check src)
  let ⟨kind,literal⟩ ← verified ((Header.word src 16 2 (src[5]! == 2)).toOption = some 3 ∧ name.startsWith "@" = false)
  let ⟨some ns,before⟩ ← Wheel.acquire (pathNames? mid) | none
  let ⟨cache⟩ ← verified (cacheMarker mid = false)
  let ⟨cut,remove,objects,hn,empty⟩ ← removal mid name.toUTF8 ns before ⟨named,linked⟩ cache
  have retained := delivered.2.2.imp fun os ⟨source,seen⟩ => And.intro source (objects ▸ (show PathRemoval.objectValues mid = .ok os from seen))
  return ⟨(ws,cut),delivered,remove_reads remove,retained,hn,empty,by
    obtain ⟨old,runtime,diff⟩ := prior
    have dropped : ResolutionCache.edit mid (fun _ => pure true) (Dynamic.remove · true []) = .ok (emit mid cut) := by
      simp [ResolutionCache.edit,cache,remove]
    exact ⟨_,orig,publish literal head (okOfSome kind) orig runtime diff delivered.1 ⟨named,linked⟩ ⟨ns,before,dropped⟩ hn⟩⟩
end WheelProvider
