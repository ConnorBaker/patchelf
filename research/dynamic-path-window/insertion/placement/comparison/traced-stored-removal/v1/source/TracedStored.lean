import TracedPathContext
import RuntimeSymbolBranches
namespace ElfDenotation.TracedPath
open Growth LocalRoles RoleCore SymbolObservation NameOnly.RuntimeCore RuntimeSymbolBindings

def slot (s : Input) := s.owner.offset.val+s.rows.length*16
def Effect (src dst : Buffer) (text : Text) : Prop := ∃ retained names,
  observe src = .ok (([],retained),names) ∧ observe dst = .ok (([(29,text)],retained),names)
def Useful (src : Buffer) (text : Text) : Prop :=
  ∃ c : Context src, RunpathChoice.Stored src text ∧ Safe c (slot c.runtime) 16

structure Result (src : Buffer) (text : Text) where
  target : Buffer
  useful : Useful src text
  effect : Effect src target text

theorem stored_transport (c : Context src) (p : PoolSlot.Plan src text)
    (safe : Safe c (slot c.runtime) 16) :
    ∃ d : Context (PoolSlot.emit p.before .runpath p.code.index),
      d.runtime=append c.runtime p.code.index ∧ d.address=c.address ∧ d.layout=c.layout ∧
      d.cells=c.cells ∧ d.support=c.support := by
  have input := storedInputs p
  have eq := Except.ok.inj (c.inputRead.symm.trans input.1)
  have sz : (PoolSlot.emit p.before .runpath p.code.index).size=src.size := by
    simp [PoolSlot.emit,TrailingReactivation.fill,ScheduleMaterialization.eagerBuffer_eq]
  apply c.transport sz (eq ▸ input.2) ((RuntimeSymbolSelection.address_append ..).trans c.addressRead)
  · rw [sz,RuntimeSymbolSelection.check_append]; exact c.associated
  · intro i member
    apply DirectSlot.fillOutside
    simpa only [eq,slot,ofBoundary,StrippedRemoval.position] using safe i member

def realize (c : Context src) (p : PoolSlot.Plan src text) (prepared : PoolSlot.prepare src text=.ok p)
    (safe : Safe c (slot c.runtime) 16) : Result src text := by
  let dst := PoolSlot.emit p.before .runpath p.code.index
  let weak := RunpathChoice.storedResult (src:=src) (text:=text)
    ⟨dst,p,prepared,by simp [PoolSlot.run,prepared,dst,Except.map],PoolSlot.emit_effect p .runpath⟩
  refine ⟨dst,⟨c,⟨p.before,p.slots.next,p.slots.got,p.code.index,p.source,p.slots.room,p.code.denotes⟩,safe⟩,?_⟩
  obtain ⟨d,_,_,_,cells,_⟩ := stored_transport c p safe
  obtain ⟨retained,before,after⟩ := weak.effect
  refine ⟨retained,c.cells.map Cell.semanticName,?_,?_⟩
  · simp only [observe,before,c.names,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · change RunpathChoice.observe dst = .ok ([(29,text)],retained) at after
    have names : RuntimeSymbolSelection.observeNames dst = .ok (c.cells.map Cell.semanticName) := by simpa only [cells] using d.names
    simp only [observe,after,names,Bind.bind,Except.bind,Pure.pure,Except.pure]

def set (src : Buffer) (text : Text) : Except String (Result src text) := do
  let c ← capture src
  let ⟨p,prepared⟩ ← MonadAttach.attach (PoolSlot.prepare src text)
  if safe : Safe c (slot c.runtime) 16 then return realize c p prepared safe
  else throw "stored row overlaps recorded interpretation"

theorem set_useful (useful : Useful src text) : ∃ r, set src text=.ok r := by
  obtain ⟨c,⟨b,next,got,i,read,room,text⟩,safe⟩ := useful
  obtain ⟨p,prepared⟩ := PoolSlot.prepare_success read room i text
  exact ⟨realize c p prepared safe,by simp only [set,capture_source c,
    SharedLoadGeometry.attach_ok _ prepared,Bind.bind,Except.bind,safe,↓reduceDIte,Pure.pure,Except.pure]⟩
end ElfDenotation.TracedPath
