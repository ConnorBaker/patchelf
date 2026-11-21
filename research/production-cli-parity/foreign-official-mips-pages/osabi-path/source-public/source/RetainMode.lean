import RolesGuard
open Patchelf Elf ClassView StoredNeeded
set_option smartUnfolding false
namespace ModeVirtual
private instance : ReflBEq ByteArray where
  rfl := by intro a; cases a with | mk arr => exact beq_self_eq_true arr
private theorem mapM_convert (xs : List α) (f : α → Except String β) (g : α → Except String γ)
    (convert : β → γ) (each : ∀x∈xs,g x=convert <$> f x) :
    xs.mapM g=List.map convert <$> xs.mapM f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,each a (by simp)]
    have rest := ih (fun x hx => each x (by simp [hx]))
    rw [rest]
    cases h : f a <;> cases ht : xs.mapM f <;> rfl

def modeValues (tag : Nat) (values : List (Nat×List (Option (Nat×Nat)×Array (Nat×ByteArray)))) :=
  values.map fun (page,roles) => (page,roles.map (transform tag))

theorem roles_forward (s : ModeWitness.Scene src text tag) (c : Reading s)
    (mode : tag=15 ∨ tag=29) :
    s.v.mipsRoles (emit src s.ws) false=modeValues tag <$> s.v.mipsRoles src false := by
  rw [mipsRoles_entry,mipsRoles_entry]
  simp only [View.worldValues,c.original,c.freshWorlds,Bind.bind,Except.bind]
  apply mapM_convert
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hw
  have inner := mapM_convert c.worlds[i].2.2 (entry s.v src c.worlds[i].1 c.worlds[i].2.1)
    (entry s.v (emit src s.ws) c.worlds[i].1 c.worlds[i].2.1) (transform tag) (by
      intro origin member
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem member
      exact entry_forward s c mode (c.each ⟨i,hi⟩ ⟨j,hj⟩) _)
  rw [inner]
  cases c.worlds[i].2.2.mapM (entry s.v src c.worlds[i].1 c.worlds[i].2.1) <;> rfl

private theorem lookup_values (values : List (Nat×List (Option (Nat×Nat)×Array (Nat×ByteArray)))) (page : Nat) :
    (modeValues tag values).lookup page=(values.lookup page).map (List.map (transform tag)) := by
  induction values with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨p,r⟩
    simp only [modeValues,List.map_cons,List.lookup_cons]
    split <;> simp_all [modeValues]

theorem retained (s : ModeWitness.Source src text tag) (c : Capture s)
    (mode : tag=15 ∨ tag=29) (mips : linuxMips32 src=true)
    (old : List (Nat×List (Option (Nat×Nat)×Array (Nat×ByteArray))))
    (original : s.v.mipsRoles src false=.ok old)
    (unique : ∀p r, (p,r)∈old → old.lookup p=some r) :
    retainMipsRoles src (emit src s.ws) (some (setPathRefs tag none))=.ok () := by
  have next := roles_forward s.toScene c.reading mode
  rw [original] at next
  have next' : s.v.mipsRoles (emit src s.ws) false=.ok (modeValues tag old) := next
  have same : old.all (fun (page,roles) => ((modeValues tag old).lookup page).any
      (fun actual => actual==roles.map (fun (word,refs) => (word,setPathRefs tag none refs))))=true := by
    apply List.all_eq_true.mpr
    rintro ⟨p,r⟩ member
    dsimp only
    rw [lookup_values,unique p r member]
    change (r.map (transform tag)==r.map (transform tag))=true
    exact beq_self_eq_true _
  simp only [retainMipsRoles,mips,if_true,Option.isNone_some,Option.isSome_some,
    s.seen,c.freshView,original,next',Bind.bind,Except.bind,Pure.pure,Except.pure,same,need]
end ModeVirtual
#print axioms ModeVirtual.retained
