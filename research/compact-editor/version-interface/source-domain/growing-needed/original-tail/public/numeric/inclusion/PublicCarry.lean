import NamedAdmission
import SourcePublication
import GrowthAdmission
import ObjectAdmission
import NumericAdmission
open Editor Header Dynamic Acquisition FileReading
open private Image Image.dynamic Image.ps Image.pool Image.operands Image.references Image.editReads Image.objectValues
  Image.dynamicObjects Reference Reference.toOperand image hasProgram from Editor.Dynamic
open private idx role spelling from Resident
open private wanted from SourceOperands
open private held from WheelOperands
namespace Wheel
private abbrev Includes (a b : Option α) := ∀ x, a = some x → b = some x
private theorem common {a : Option α} {f g : α → Option β}
    (h : ∀ x, a = some x → Includes (f x) (g x)) : Includes (a.bind f) (a.bind g) := by
  rintro z ok
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨x,hx,h x hx z rest⟩

theorem carriesTicket {src old new : ByteArray} :
    Includes (sourceTicket src old new) (ticket src old new) := by
  unfold sourceTicket ticket
  apply common; rintro ⟨v,hv⟩ _
  apply common; rintro ⟨rs,hr⟩ _
  apply common; rintro ⟨program⟩ _
  cases repEq : rs.find? (fun r => (replaceNeeded [(old,new)] (role r,spelling r)).2 != spelling r) with
  | none => exact fun x h => h
  | some rep =>
    apply common; rintro ⟨clean⟩ _
    apply common; rintro ⟨roles⟩ _
    apply common; rintro ⟨changed⟩ _
    apply common; rintro ⟨support,hSupport⟩ _
    apply common; rintro ⟨retired,hRetired⟩ _
    apply common; rintro ⟨empty⟩ _
    apply common; rintro ⟨⟨pool,ix⟩,picked⟩ _
    apply common; rintro ⟨chosen⟩ _
    apply common; rintro ⟨absent⟩ _
    apply common; rintro ⟨permitted⟩ _
    intro winner ok
    obtain ⟨⟨move,placed⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨table,original⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨fixed⟩,hDirs,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨fresh,rows,⟨geom,stored,_,shape⟩⟩,hRows,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨dyn⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨nums⟩,hNum,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨os,orig,obj⟩,hObj,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨f,hf⟩,pf⟩ := Option.isSome_iff_exists.mp
      (TableTransport.prediction_from_origin hDirs hRows)
    cases Except.ok.inj (hf.symm.trans geom)
    obtain ⟨⟨ops,ho⟩,po⟩ := Option.isSome_iff_exists.mp
      (Origin.numericAdmission (Option.isSome_iff_exists.mpr ⟨_,hNum⟩))
    obtain ⟨⟨after,_,ha⟩,pa,eq⟩ := objectFrameHeld hObj
    have eqOps := Except.ok.inj (ho.symm.trans nums)
    dsimp only at eqOps eq
    subst ops after
    obtain rfl := Option.some.inj ok
    have aq {α : Type} {e : Except String α} {x} (h : e = .ok x) : acquire e = some ⟨x,h⟩ := by
      simp [acquire,witness_ok h,Except.toOption]
    rw [aq placed]; dsimp only [bind,Option.bind]
    rw [pf]; dsimp only [bind,Option.bind]
    simp [FileReading.verified,stored,po,wanted,aq orig,pa]

private theorem bindOf {a b : Option α} {f g : α → Option β} (admit : Includes a b)
    (next : ∀ x, a = some x → Includes (f x) (g x)) : Includes (a.bind f) (b.bind g) := by
  intro z ok
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨x,admit x hx,next x hx z rest⟩

theorem carriesSecond {src old new : ByteArray} :
    Includes (sourceSecond src old new) (second src old new) := by
  intro ws yes
  obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp yes
  exact Option.map_eq_some_iff.mpr ⟨x,carriesTicket x hx,eq⟩

theorem carriesFile {src : ByteArray} {file old new path : String} :
    ∀ x, fromSource src file old new path = some x → construct src file old new path = some x := by
  change Includes _ _
  unfold fromSource construct
  apply common; rintro ⟨w,stage,render⟩ firstOk
  apply bindOf carriesSecond; rintro ⟨ws,props⟩ _
  apply bindOf
  · intro x h
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (TableTransport.retainedAdmission (Option.isSome_iff_exists.mpr ⟨_,h⟩))
    simpa [Subsingleton.elim x y] using hy
  · intro _ _ x h; exact h
end Wheel
