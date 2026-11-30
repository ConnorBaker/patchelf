import SonameFile
import RemoveSource

open Editor Header Dynamic FileReading CommandLaw
open OrderedNames

namespace WheelProvider
private abbrev paths (ns : Names) := ns.filter (fun r => r.1 == 15 || r.1 == 29)
def Result (src : ByteArray) (name : String) (steps : Writes × Writes) : Prop :=
  let mid := emit src steps.1
  let out := emit mid steps.2
  Wheel.Delivered src mid (OrderedNames.setName name.toUTF8) ∧ (∃ p : ElfTheory.Removal.FilterResult mid .paths, p.Published out) ∧
    (∃ os, PathRemoval.objectValues src = .ok os ∧ PathRemoval.objectValues out = .ok os) ∧ Named out name.toUTF8 ∧
    (∃ ns, pathNames? out = .ok (some ns) ∧ paths ns = []) ∧
    ∃ original, soname src = .ok original ∧ OrderedNames.FileResult src out name original true

def construct (src : ByteArray) (name : String) : Option {s : Writes × Writes // Result src name s} := do
  let ⟨(ws,_),delivered,orig,prior,named,linked,_⟩ ← OrderedNames.sonameFile src name
  let mid := emit src ws
  let ⟨(),head⟩ ← Wheel.acquire (Header.check src)
  let ⟨kind,literal⟩ ← verified ((Header.word src 16 2 (src[5]! == 2)).toOption = some 3 ∧ name.startsWith "@" = false)
  let ⟨some ns,before⟩ ← Wheel.acquire (pathNames? mid) | none
  let p ← PathRemoval.retained mid
  let ⟨fresh,geom⟩ ← Wheel.predicted mid p.writes
  let ⟨hn⟩ ← namedAfter mid p.writes fresh geom name.toUTF8
  have retained := delivered.2.2.imp fun os ⟨source,seen⟩ => And.intro source (p.objects ▸ (show PathRemoval.objectValues mid = .ok os from seen))
  return ⟨(ws,p.writes),delivered,p.package,retained,hn,p.named,by
    obtain ⟨old,runtime,diff⟩ := prior
    exact ⟨_,orig,publish literal head (okOfSome kind) orig runtime diff delivered.1 ⟨named,linked⟩ ⟨ns,before,p.result⟩ hn⟩⟩
end WheelProvider
