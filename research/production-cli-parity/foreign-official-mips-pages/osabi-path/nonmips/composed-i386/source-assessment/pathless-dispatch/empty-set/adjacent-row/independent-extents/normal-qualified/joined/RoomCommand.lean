import Qualified
import RoomRoles
open Patchelf Elf ClassView StoredNeeded CLI PoolAppend I386Image
namespace I386Construction
set_option smartUnfolding false

private theorem noPlan (o : Source staged text)
    (short : (o.v.format.checkSpare staged o.dyn.file o.ids.size).isOk=false) :
    ¬ Nonempty (Direct.Plan staged text tag page) := by
  rintro ⟨p⟩
  have hv : p.source.v=o.v := Except.ok.inj (p.source.viewRead.symm.trans o.viewRead)
  have named := p.source.named
  rw [hv] at named
  have hd : p.source.dyn=o.dyn := Except.ok.inj (named.symm.trans o.named)
  have spare := p.prepared.spare
  simp only [Source.ids,Source.base,hv,hd] at spare short
  rw [spare] at short
  contradiction

private theorem chooseRoom (o : Source staged text)
    (short : (o.v.format.checkSpare staged o.dyn.file o.ids.size).isOk=false)
    (room : o.v.pathRoom staged=.ok middle)
    (success : Direct.construct middle text tag page=.ok ⟨out,effect⟩) :
    directWithRoom staged text tag page=.ok out := by
  have absent := noPlan (tag:=tag) (page:=page) o short
  unfold directWithRoom
  cases h : Direct.prepare staged text tag page with
  | ok p => exact False.elim (absent ⟨p⟩)
  | error e =>
    have miss : Direct.construct staged text tag page=.error e := by simp [Direct.construct,h,bind,Except.bind]
    simp [miss,o.viewRead,room,success,bind,Except.bind,pure,Except.pure]

def RoomResult (src text : ByteArray) (force : Bool) (code : UInt8) (out : ByteArray) : Prop :=
  ∃ m : OriginalMeaning src text force code out, ∃ rows refs,
    IndependentSizes.Roles pathStringTag m.staged m.preparedInput rows refs

/-- Source applicability uses the first terminator, original byte authority and
    the existing source qualifier on the deterministic size-field assignments. -/
def qualifiedRoomAt (h : Header input code) (text : ByteArray) (force : Bool) :
    Except String {out // RoomResult input text force code out} := do
  let o ← original h.staged text
  let ⟨short⟩ ← demand ((o.v.format.checkSpare h.staged o.dyn.file o.ids.size).isOk=false)
    "original DYNAMIC already has a spare row"
  let ⟨(ws,rs),plan⟩ ← getRead (o.v.pathRoomPlan h.staged)
  let ⟨lic⟩ ← demand (Licensed h.staged ws rs) "DYNAMIC extent assignments conflict with a source read"
  let middle := emit h.staged ws
  have room : o.v.pathRoom h.staged=.ok middle := by
    simpa only [View.pathRoom,plan,bind,Except.bind,middle] using DynamicRows.write_useful lic
  let frame ← IndependentSizes.roleFrame pathStringTag o ws
  let out ← constructed input middle text h.original (if force then 15 else 29) 4096 code h.seen
  return ⟨out.val,by
    obtain ⟨m⟩ := out.property
    obtain ⟨e,he⟩ := m.construction
    exact ⟨⟨h.original,h.staged,h.seen,h.stage,h.elf32,h.little,h.machine,
      PoolAppend.names_of_class h.seen h.elf32,middle,chooseRoom o short room he,m⟩,frame.val.1,frame.val.2,frame.property⟩⟩

/-- Qualify the preferred original stage first. When it declines, the room
    certificate must establish actual refusal of the preferred pure producer. -/
def qualifiedChoice (src text : ByteArray) (force : Bool) (code : UInt8) := do
  let h ← header src code
  match qualifiedAt h text force with
  | .ok preferred => return preferred
  | .error why =>
    let .ok extended := qualifiedRoomAt h text force | throw why
    return ⟨extended.val,by obtain ⟨m,_⟩ := extended.property; exact ⟨m⟩⟩

theorem preferredChoice (hit : qualified src text force code=.ok r) :
    qualifiedChoice src text force code=.ok r := by
  unfold qualified at hit
  unfold qualifiedChoice
  cases hh : header src code with
  | error e => simp [hh,bind,Except.bind] at hit
  | ok h => simp only [hh,bind,Except.bind] at hit ⊢; rw [hit]; rfl

/-- The prior original-source qualifier still certifies direct construction on
    the OS-ABI stage itself, including the full original-to-final Meaning. -/
theorem firstQualification (hit : qualified src text force code=.ok res) :
    ∃ h : Header src code, header src code=.ok h ∧
      Nonempty (Meaning src h.staged h.original text (if force then 15 else 29) 4096 code res.val) := by
  unfold qualified qualifiedAt at hit
  cases hh : header src code with
  | error e => simp [hh,bind,Except.bind] at hit
  | ok h =>
    cases hc : constructed src h.staged text h.original (if force then 15 else 29) 4096 code h.seen with
    | error e => simp [hh,hc,bind,Except.bind] at hit
    | ok result =>
      simp only [hh,hc,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at hit
      exact ⟨h,rfl,hit ▸ result.property⟩
end I386Construction
#print axioms I386Construction.firstQualification
#print axioms I386Construction.preferredChoice
