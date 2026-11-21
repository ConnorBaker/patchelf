import Finished
import SoleProfileControl
import AdmitScrub
import OriginalDomain
open Patchelf Elf ClassView Fields Fields.Columns
open Patchelf.Research.MipsGrowth DirectRelocations
namespace Patchelf.Research.Growth
private def observed (r : Except String α) : Except String {x // r=.ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
private def require (why : String) (prop : Prop) [Decidable prop] : Except String (PLift prop) :=
  if h : prop then .ok ⟨h⟩ else .error why
private instance (p m es q) : Decidable (Frame p m es q) := by unfold Frame Apart; infer_instance
private instance (p m es v a n) : Decidable (Sole.windowCheck p m es v a n) := by unfold Sole.windowCheck; split <;> infer_instance

set_option maxHeartbeats 850000 in
def originalRel (src b text : ByteArray) (o : Origins) (refs : Array Ref) (page : Nat) (c : Chosen o b text refs page)
    (parsed : view src=.ok o.v) (scrub : mipsPathSource o.v src false=.ok b)
    (r : FinishRights o b text refs c.plan (extractWords c.plan.operations.writes.toList)) :
    Except String (PLift (∀ out, c.plan.emit=.ok out → retainRuntimeRelocations src out=.ok ())) := do
  let v := o.v
  let p := c.plan
  let es := extractWords p.operations.writes.toList
  let m := o.move b text
  let d := o.dyn.file
  let va := progs v p es r.dyn .address
  let ⟨(base,rows),old⟩ ← observed (v.readDynamicExtent src none (v.dynamicExtents src v.pht.pos) "ambiguous runtime DYNAMIC")
  let ⟨tables,seen⟩ ← observed (v.observeRelocationRows src none rows sample)
  let ⟨covered⟩ ← admitScrub v src rows
  let ⟨rights⟩ ← require "source relocation windows" (∀ q∈selectedWindows rows, Sole.windowCheck p m es v q.1 q.2)
  let ⟨source⟩ ← require "source relocation declaration" (v.i386Pages src=none ∧ v.dynamicExtents src v.pht.pos=#[⟨base,d.len⟩] ∧ d.len≠0)
  let ⟨coords⟩ ← require "original and planned relocation coordinates" (∀ k∈tags, coord rows k=coord r.rows k)
  let ⟨decl⟩ ← require "planned dynamic declaration" (plannedExtents v p es=#[⟨va,d.len⟩] ∧ hdr p es .machine=8)
  have old' : v.readDynamicExtent src none #[⟨base,d.len⟩] "ambiguous runtime DYNAMIC"=.ok (base,rows) := source.2.1 ▸ old
  have clean : v.observeRelocationRows src none rows sample=v.observeRelocationRows p.staged none rows sample := by
    obtain ⟨_,clean,read⟩ := covered
    cases scrub.symm.trans clean
    exact read.trans (congrArg (fun buf => v.observeRelocationRows buf none rows sample) c.staged.symm)
  have refl := Sole.retained src v p m es c.profile r.geometry ⟨c.format.symm,Sole.checked_windows rights⟩ coords
    parsed source.1 source.2.1 source.2.2 old' seen clean decl.2 va d r.dynOwner r.mapped.addr decl.1 r.active
  return ⟨fun _ em => by obtain ⟨_,ok,_,_,accepted⟩ := refl; cases ok.symm.trans em; exact accepted⟩
end Patchelf.Research.Growth
