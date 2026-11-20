import RuntimeSymbolBranches
import SymbolChoiceSource

namespace ElfDenotation.SymbolRunpathChoice
open Growth LocalRoles RoleCore RuntimeSymbolBindings
open NameOnly.RuntimeCore SingleSourceNewText

/-- Strengthen an existing alternative with its own source footprint. -/
def StoredReady (c : Context src) (text : Text) : Prop :=
  RunpathChoice.Stored src text ∧ clear c (storedWrites c.runtime) = true

def FreshReady (c : Context src) (text : Text) : Prop :=
  ∃ o h programs payload owner last,
    runtimeHeader src = .ok (o,h) ∧ readPrograms src o h = .ok programs ∧
    SharedDynamicFormat.decode RuntimeTrailingRemoval.owners src o programs = .ok payload ∧
    programs.filter (fun p => p.kind.val == 2) = [owner] ∧ Resources src o h payload owner text last ∧
    clear c (freshWrites c.runtime payload.pool text) = true

def Useful (src : Buffer) (text : Text) : Prop := ∃ c : Context src, StoredReady c text ∨ FreshReady c text

structure Result (src : Buffer) (text : Text) where
  target : Buffer
  policy : RunpathChoice.Policy
  useful : Useful src text
  observed : ∃ c : Context src, ∃ idx, Effect src target text ∧ Nonempty (Transport c idx target)

theorem Result.effect (r : Result src text) : Effect src r.target text := by
  obtain ⟨_,_,effect,_⟩ := r.observed; exact effect

theorem Result.transport (r : Result src text) : ∃ c : Context src, ∃ idx, Nonempty (Transport c idx r.target) := by
  obtain ⟨c,idx,_,t⟩ := r.observed; exact ⟨c,idx,t⟩

private def fromStored (c : Context src) (p : PoolSlot.Plan src text)
    (prepared : PoolSlot.prepare src text = .ok p) (ok : clear c (storedWrites c.runtime) = true) :
    Result src text := by
  let dst := PoolSlot.emit p.before .runpath p.code.index
  let weak := RunpathChoice.storedResult (src:=src) (text:=text)
    ⟨dst,p,prepared,by simp [PoolSlot.run,prepared,dst,Except.map],PoolSlot.emit_effect p .runpath⟩
  refine ⟨dst,.stored,⟨c,Or.inl ⟨⟨p.before,p.slots.next,p.slots.got,p.code.index,
    p.source,p.slots.room,p.code.denotes⟩,ok⟩⟩,?_⟩
  have inputs := storedInputs p
  have same := Except.ok.inj (c.inputRead.symm.trans inputs.1)
  refine ⟨c,p.code.index,?_⟩
  apply c.finish (dst:=dst) (idx:=p.code.index) (writes:=storedWrites c.runtime) ok _ _ weak.effect
  · dsimp [Framed]
    refine ⟨by simp [dst,PoolSlot.emit,TrailingReactivation.fill,ScheduleMaterialization.eagerBuffer_eq],?_⟩
    intro i away
    apply DirectSlot.fillOutside
    have row := away ((slot c.runtime),16) (by simp [storedWrites])
    simpa only [same,slot,ofBoundary,StrippedRemoval.position] using row
  · simpa only [same] using inputs.2

def stored (c : Context src) (text : Text) : Except String (Result src text) := do
  let ⟨p,h⟩ ← MonadAttach.attach (PoolSlot.prepare src text)
  if ok : clear c (storedWrites c.runtime) then return fromStored c p h ok
  else throw "stored RUNPATH row overlaps symbol observation"

private def fromFresh (c : Context src) (x : SingleSourceNewText.Result src text)
    (run : SingleSourceNewText.run src text = .ok x)
    (ok : clear c (freshWrites c.runtime x.old.pool text) = true) : Result src text := by
  let weak := RunpathChoice.freshResult x
  refine ⟨x.target,.fresh,?_,?_⟩
  all_goals
    obtain ⟨o,h,ps,payload,owner,last,hh,hp,hd,ho,g⟩ := x.admitted
    have built := run_realize hh hp hd ho g
    obtain rfl := Except.ok.inj (run.symm.trans built)
  · exact ⟨c,Or.inr ⟨o,h,ps,payload,owner,last,hh,hp,hd,ho,g,ok⟩⟩
  · have inputs := freshInputs hh hp hd ho g
    have same := Except.ok.inj (c.inputRead.symm.trans inputs.1)
    refine ⟨c,⟨_,g.index⟩,?_⟩
    apply c.finish (dst:=(realize hh hp hd ho g).target) (idx:=⟨_,g.index⟩) (writes:=freshWrites c.runtime payload.pool text) ok _ _ weak.effect
    · refine ⟨rfl,?_⟩
      intro i away
      have txt := away (SingleSourceNewText.textPosition payload.pool text,text.val.length+1) (by simp [freshWrites])
      have row := away (slot c.runtime,16) (by simp [freshWrites,storedWrites])
      apply (writes_frame hh hp hd ho g i _ _).2
      · simpa [Nat.add_assoc] using txt
      · simpa [slot,same] using row
    · simpa only [same] using inputs.2

def fresh (c : Context src) (text : Text) : Except String (Result src text) := do
  let ⟨x,h⟩ ← MonadAttach.attach (SingleSourceNewText.run src text)
  if ok : clear c (freshWrites c.runtime x.old.pool text) then return fromFresh c x h ok
  else throw "fresh RUNPATH writes overlap symbol observation"

/-- Precedence is applied after each alternative's own source clearance. -/
def set (src : Buffer) (text : Text) : Except String (Result src text) := do
  let c ← capture src
  match stored c text with
  | .ok result => return result
  | .error _ => fresh c text

theorem accepts_iff : (set src text).isOk ↔ Useful src text := by
  constructor
  · intro good
    cases run : set src text with
    | error => rw [run] at good; cases good
    | ok result => exact result.useful
  · rintro ⟨c,ready⟩
    simp only [set,capture_source c,Bind.bind,Except.bind]
    cases st : stored c text with
    | ok => rfl
    | error =>
      rcases ready with ⟨⟨b,n,got,i,source,room,name⟩,ok⟩ | ⟨o,h,ps,payload,owner,last,hh,hp,hd,ho,g,ok⟩
      · obtain ⟨p,prepared⟩ := PoolSlot.prepare_success source room i name
        simp only [stored,SharedLoadGeometry.attach_ok _ prepared,Bind.bind,Except.bind,dite_eq_left ok,
          Pure.pure,Except.pure] at st
        cases st
      · have built := SingleSourceNewText.run_realize hh hp hd ho g
        simp only [fresh,SharedLoadGeometry.attach_ok _ built,Bind.bind,Except.bind]
        have good : clear c (freshWrites c.runtime (realize hh hp hd ho g).old.pool text) = true := ok
        rw [dite_eq_left good]
        rfl

end ElfDenotation.SymbolRunpathChoice
