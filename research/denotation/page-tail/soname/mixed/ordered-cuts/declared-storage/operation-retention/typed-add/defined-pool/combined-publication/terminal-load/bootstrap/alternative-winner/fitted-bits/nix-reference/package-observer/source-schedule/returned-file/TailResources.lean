import Tail
open Patchelf Elf ClassView StoredNeeded SourceWindow
namespace SourceWindow
attribute [local instance] byteArrayLawfulBEq
private def require (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private def reads (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages)
    (ps : List (Span × ObjectPayload)) : Except String (PLift (∀ s w, (s,w) ∈ ps →
    objectPayload v (emit src ws) ls s = .ok w)) := do
  match ps with
  | [] => return ⟨by simp⟩
  | (a,b)::rest =>
    let ⟨value,e⟩ ← marked (objectPayload v src ls a)
    let ⟨same⟩ ← require ((value == b) = true) "inconsistent original tail payload"
    let cells := (VersionSupport.pieces ls a).filterMap (VersionSupport.cell src.size ls)
    let ⟨rights⟩ ← require (∀ s ∈ cells, Licensed src ws [s]) "assignment changes a LOAD-tail source window"
    let ⟨tail⟩ ← reads src ws v ls rest
    return ⟨by
      intro s w mem
      rcases List.mem_cons.mp mem with eq | hr
      · cases eq
        exact (VersionSupport.objectPayload_eq (v:=v) rights).trans (e.trans (congrArg Except.ok (eq_of_beq same)))
      · exact tail s w hr⟩

private def modes (src : ByteArray) (ws : Words) (v : View) (progs : Licensed src ws (programReads v))
    (ds : InitialLoadTail.Demand) : Except String (PLift (Frozen ds v (emit src ws))) := do
  match ds with
  | [] => return ⟨by simp [Frozen]⟩
  | (mode,ps)::rest =>
    let ⟨(ls,pht),act⟩ ← marked (InitialLoadTail.activation v src mode)
    let ⟨all⟩ ← reads src ws v ls ps
    let ⟨others⟩ ← modes src ws v progs rest
    return ⟨by
      intro m pairs mem
      rcases List.mem_cons.mp mem with eq | hr
      · cases eq
        exact ⟨ls,pht,(activation_for _ progs).trans act,all⟩
      · exact others m pairs hr⟩

def tails (src : ByteArray) (ws : Words) :
    Except String {ds // InitialLoadTail.fromImage src = .ok ds ∧
      InitialLoadTail.placeWith true ds (emit src ws) = .ok (emit src ws)} := do
  let ⟨ds,original⟩ ← marked (InitialLoadTail.fromImage src)
  let ⟨v,parsed⟩ ← marked (view src)
  let ⟨f,id⟩ ← marked (identify src)
  let ⟨fmt⟩ ← require (f = v.format) "original format differs"
  let ⟨metadata⟩ ← require (Licensed src ws (DormantFrame.footprint src v.format)) "assignment changes original table geometry"
  let ⟨progs⟩ ← require (Licensed src ws (programReads v)) "assignment changes activation"
  let ⟨coverage⟩ ← modes src ws v progs ds
  return ⟨ds,original,by
    have ve := (DormantFrame.view_emit_footprint src ws v.format (fmt ▸ id) metadata).trans parsed
    have hold := tail_retains coverage
    cases h : ds.isEmpty <;> simp [InitialLoadTail.placeWith,h,ve,hold,Except.isOk,Except.toBool,bind,Except.bind,pure,Except.pure]⟩
end SourceWindow
#print axioms SourceWindow.tails
