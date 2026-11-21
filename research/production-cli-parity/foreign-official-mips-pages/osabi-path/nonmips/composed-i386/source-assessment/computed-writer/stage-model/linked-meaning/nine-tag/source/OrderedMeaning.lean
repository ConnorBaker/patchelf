import ReadPlan
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image
namespace PoolAppend
private theorem checked {orig dst : ByteArray} {before after} {v u : View}
    (hv : view orig=Except.ok v) (hu : view dst=Except.ok u)
    (old : v.stringRoles orig keep=Except.ok before) (new : u.stringRoles dst keep=Except.ok after)
    (ok : checkPathRoleRequest before after req []=Except.ok ()) :
    checkPathStringRoles orig dst req [] keep=Except.ok () := by
  by_cases identity : (orig[4]? != some 1 || orig[5]? != some 1)=true
  · simp [checkPathStringRoles,identity,pure,Except.pure]
  by_cases pages : (v.i386Pages orig).isSome=true
  · simp [checkPathStringRoles,identity,hv,hu,pages,old,new,ok,bind,Except.bind,pure,Except.pure]
  · simp [checkPathStringRoles,identity,hv,pages,bind,Except.bind,pure,Except.pure]

/-- The original and ABI-staged source must agree on the enrolled names. Only
    source rows are inspected to establish the effect of the counted append. -/
def Prepared.orderedNames (o : Source staged raw) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o))
    (original : ByteArray) (v : View) (sourceView : view original=Except.ok v) (enrolled : Nat → Bool) :
    Except String {refs : Array (Nat × ByteArray) //
      (do (← view original).stringRoles original enrolled)=Except.ok [refs,refs,refs] ∧
      (do (← view (q.stage.model o).out).stringRoles (q.stage.model o).out enrolled)=
        .ok (List.replicate 3 (refs.push (tag,InterpSection.visible raw))) ∧
      checkPathStringRoles original (q.stage.model o).out (some (tag,raw)) [] enrolled=Except.ok ()} := do
  let p := q.stage.model o
  let ⟨before,sourceRead⟩ ← getRead (v.stringRoles original enrolled)
  let plan ← q.readPlan o s enrolled
  let refs := plan.refs
  let new := refs.push (tag,InterpSection.visible raw)
  have fresh : p.v.stringRoles p.out enrolled=Except.ok [new,new,new] := plan.roles
  let ⟨agree⟩ ← demand (before=[refs,refs,refs] ∧ refs.filter (fun r => pathTag r.1)=#[]) "original and staged ordered pathless roles differ"
  have goal : checkPathRoleRequest [refs,refs,refs] [new,new,new] (some (tag,raw)) []=Except.ok () := by
    letI : LawfulBEq ByteArray := byteArrayLawfulBEq
    obtain ⟨_,_,_,nonempty,tags,_⟩ := q.profile
    have pt : pathTag tag=true := by rcases tags with rfl|rfl <;> decide
    have kept : refs.filter (fun r => !pathTag r.1)=refs := Array.filter_eq_self.mpr
      (fun x hx => by simpa using Array.filter_eq_empty_iff.mp agree.2 x hx)
    simp [checkPathRoleRequest,new,pt,agree.2,kept,nonempty,
      InterpSection.visible,need,pure,Except.pure]
  have originalRows := sourceRead.trans (congrArg Except.ok agree.1)
  return ⟨refs,by simp [sourceView,originalRows,bind,Except.bind],
    by simpa only [s.geometry.parsed,bind,Except.bind,List.replicate_succ,List.replicate_zero] using fresh,
    checked sourceView s.geometry.parsed originalRows fresh goal⟩
end PoolAppend
#print axioms PoolAppend.Prepared.orderedNames
