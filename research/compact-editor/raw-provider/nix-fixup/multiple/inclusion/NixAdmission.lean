import Admission
import NixPackage
open Editor CommandLaw
namespace NixFixup
private abbrev PriorSetter := (rev : Bool) → (src : ByteArray) → (text : String) →
  Except String {out // Fit.WriteFact rev src out text ∧ Fit.OrderedPublished rev src out text}

def usingSetter (setter : PriorSetter) (src : ByteArray) (eligible : ByteArray → Bool) : Except String (Publication src eligible) := do
  let construct (rev : Bool) dep old (names : Dynamic.pathNames? src = .ok (some (Fit.ordered rev dep old))) : Except String (Publication src eligible) := do
    let path := SearchPath.shrink (m := Id) eligible old [dep] []
    let target := (String.fromUTF8? path).getD ""
    if spelling : target.toUTF8 = path then
      let ⟨out,action,pub⟩ ← setter rev src target
      if same : (Dynamic.pathNames? src true).toOption = some (some (Fit.ordered rev dep old)) then
        return ⟨rev,dep,old,target,out,names,spelling,pub,by
          obtain ⟨head,cache,edit,changed,prev,provider,named,diff⟩ := action
          rw [named] at same
          have eq : provider = dep ∧ prev = old := by cases rev <;> simp [Fit.ordered,Except.toOption] at same <;> first | exact same | exact ⟨same.2,same.1⟩
          obtain ⟨rfl,rfl⟩ := eq
          intro file w env wr next plain quiet read opened
          apply publish (rev := rev) file target plain head names diff cache edit changed quiet read
          rw [spelling]; exact selected src prev provider eligible opened⟩
      else throw "named pool disagrees with original mapped dependency or path"
    else throw "selected path is not UTF-8"
  match h : Dynamic.pathNames? src with
  | .ok (some [(1,dep),(29,old)]) => construct false dep old h
  | .ok (some [(29,old),(1,dep)]) => construct true dep old h
  | _ => throw "requires one NEEDED and one RUNPATH"

def priorResult (src : ByteArray) (oracle : ByteArray → Bool) := usingSetter Fit.Before.qualifiedAction src oracle

private def Positive (old new : Except String α) : Prop := ∀ x, old = .ok x → new = .ok x
private theorem stable (x : Except String α) : Positive x x := fun _ h => h
private theorem next {a b : Except String α} (yes : Positive a b) (k : α → Except String β) :
    Positive (a >>= k) (b >>= k) := by
  intro x h
  cases old : a with
  | error e => simp [old,bind,Except.bind] at h
  | ok y => rw [old] at h; rw [yes y old]; exact h

theorem allPrevious (src : ByteArray) (oracle : ByteArray → Bool) :
    ∀ x, priorResult src oracle = .ok x → fromOriginal src oracle = .ok x := by
  have setters (rev : Bool) (b : ByteArray) (t : String) :
      Positive (Fit.Before.qualifiedAction rev b t) (Fit.qualifiedAction rev b t) := by
    intro x h
    have same := Fit.Before.allPrevious rev b t h
    cases e : Fit.qualifiedAction rev b t with
    | error err => rw [e] at same; contradiction
    | ok y =>
      rw [e] at same
      exact congrArg Except.ok (Subtype.ext (Except.ok.inj same))
  change Positive (usingSetter Fit.Before.qualifiedAction src oracle) (usingSetter Fit.qualifiedAction src oracle)
  unfold usingSetter
  split <;> dsimp only <;> first | exact stable _ | (split <;> first | exact stable _ | apply next; exact setters _ _ _)
end NixFixup
