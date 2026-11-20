import Init.Data.List.Sort.Lemmas
import SonameProjection
import Patchelf.Elf.ClassNeeded

namespace Patchelf.Research.RawNeeded
open Patchelf.Elf ClassView StoredNeeded

/-- Counted requests are distinct before their C-string projections are taken. -/
def visible (request : ByteArray) : ByteArray :=
  (StringTable.findNullFrom request 0 0).getD request

abbrev addAction := addedDynamicStrings
abbrev removeAction (requests : List ByteArray) := keptDynamicStrings requests false

theorem visible_terminated (read : StringTable.findNullFrom request 0 0 = some headBytes) :
    visible request = headBytes := by simp [visible,read]

example : removeAction [⟨#[255,0,65]⟩] #[(1,⟨#[255]⟩)] = #[(1,⟨#[255]⟩)] := by rfl
example : removeAction [⟨#[255]⟩] #[(1,⟨#[239,191,189]⟩),(1,⟨#[255]⟩),(14,⟨#[255]⟩)] =
    #[(1,⟨#[239,191,189]⟩),(14,⟨#[255]⟩)] := by rfl

theorem stored_row (source : storedStringPlan v src text 1 true = .ok (words,reads))
    (license : Licensed src words reads) :
    storedStringRow v src text 1 true = .ok (emit src words) := by
  simp [storedStringRow,source,DynamicRows.write_useful license,bind,Except.bind]

/-- All fields read only the original file and the proposed source assignments. -/
structure StoredSource (src text : ByteArray) where
  v : View
  selected : view src = .ok v
  noNull : StringTable.findNullFrom text 0 0 = none
  words : Words
  reads : List Span
  planned : storedStringPlan v src text 1 true = .ok (words,reads)
  license : Licensed src words reads
  effect : Soname.ActionReadback v src words (addAction [text])

def qualifyStored (src text : ByteArray) : Except String (StoredSource src text) := do
  let ⟨v,selected⟩ ← marked (view src)
  let ⟨noNull⟩ ← Soname.demand (StringTable.findNullFrom text 0 0 = none) "counted NEEDED body requires storage"
  let ⟨plan,planned⟩ ← marked (storedStringPlan v src text 1 true)
  let ⟨license⟩ ← Soname.demand (Licensed src plan.1 plan.2) "stored NEEDED conflicts with source reads"
  let effect ← Soname.qualifyAction v src plan.1 (addAction [text]) (·+1) selected
  return ⟨v,selected,noNull,plan.1,plan.2,planned,license,effect⟩

theorem stored_computes (s : StoredSource src text) :
    storedStringRow s.v src text 1 true = .ok (emit src s.words) ∧
    (do let dst ← storedStringRow s.v src text 1 true
        let v ← view dst
        v.stringRoles dst) = .ok (s.effect.before.map (addAction [text])) := by
  have run := stored_row s.planned s.license
  refine ⟨run,?_⟩
  simp [run,s.effect.targetView,s.effect.target,bind,Except.bind]

private local instance : ReflBEq ByteArray where
  rfl := by rintro ⟨xs⟩; change (xs == xs) = true; simp

theorem add_stored (s : StoredSource src text) (page : Nat) (keep : Bool) :
    addDynamicNeededBytes src [text] page keep = .ok (emit src s.words) := by
  have normalized : nameSet [text] = [text] := by simp [nameSet,List.eraseDups_cons]
  have visibleText : visible text = text := by simp [visible,s.noNull]
  have action : addAction [text] = (fun before => #[(1,text)] ++ before) := by
    funext before
    simp [addAction,addedDynamicStrings,normalized,s.noNull]
  simp [addDynamicNeededBytes,normalized,s.selected,s.noNull,
    stored_row s.planned s.license,s.effect.targetView,s.effect.source,s.effect.target,
    action,need,bind,Except.bind,pure,Except.pure]

theorem add_empty : addDynamicNeededBytes src [] page keep = .ok src := by
  simp [addDynamicNeededBytes,nameSet,pure,Except.pure]

/-- Original-source qualification implies success of the actual public producer. -/
theorem useful_add (admit : (qualifyStored src text).isOk = true) (page : Nat) (keep : Bool) :
    ∃ (out : ByteArray) (s : StoredSource src text),
      qualifyStored src text = .ok s ∧ addDynamicNeededBytes src [text] page keep = .ok out ∧
      (do let v ← view src; v.stringRoles src) = .ok s.effect.before ∧
      (do let v ← view out; v.stringRoles out) = .ok (s.effect.before.map (addedDynamicStrings [text])) ∧
      out.size = src.size := by
  cases qualified : qualifyStored src text with
  | error e => simp [qualified,Except.isOk,Except.toBool] at admit
  | ok s =>
    refine ⟨emit src s.words,s,rfl,add_stored s page keep,?_,?_,emit_size⟩
    · simp [s.selected,s.effect.source,bind,Except.bind]
    · simp [s.effect.targetView,s.effect.target,bind,Except.bind]

#print axioms useful_add

end Patchelf.Research.RawNeeded
