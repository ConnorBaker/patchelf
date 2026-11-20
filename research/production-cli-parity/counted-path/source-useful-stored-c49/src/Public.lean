import Realize
import Retained
import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace CountedStored
set_option maxHeartbeats 600000
attribute [local irreducible] checkRaw MappedPathSet.check MappedPathSet.chooseRawSet pathNameSource realization
open Patchelf.CLI.PathOccurrences
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
open Patchelf.Elf.ClassView.MappedPathSet

theorem goodOfCheck (h : checkRaw src s raw force before = .ok out) :
    before = out ∧ Good s raw force out := by
  unfold checkRaw at h
  cases hc : check src s (visible raw) force before true with
  | error e => unfold visible at hc; simp [hc,bind,Except.bind] at h
  | ok x =>
    obtain ⟨rfl,t,seen,mean,policy⟩ := check_sound hc
    unfold visible at hc
    simp only [hc,bind,Except.bind,seen] at h
    cases has : hasRequestRole s raw with
    | false => simp [has,need] at h
    | true =>
      by_cases saved : retainsCounted t raw = true
      · simp [has,saved,need,pure,Except.pure] at h
        cases h
        exact ⟨rfl,t,seen,eq_of_beq mean,eq_of_beq policy,saved⟩
      · simp [has,saved,need,pure,Except.pure] at h

theorem bindsGood {candidate : Except String ByteArray}
    (h : (candidate >>= checkRaw src s raw force) = .ok out) : Good s raw force out := by
  cases c : candidate with
  | error _ => simp [c,bind,Except.bind] at h
  | ok x => exact (goodOfCheck (by simpa [c,bind,Except.bind] using h)).2

abbrev Required (s : PathNameSource) raw force := normalize s.meaning ≠ someMeaning s.meaning (visible raw) force

theorem different (read : pathNameSource src = .ok (some s)) (requires : Required s raw force)
    (good : Good s raw force out) : src ≠ out := by
  rintro rfl
  obtain ⟨t,r,m,_,_⟩ := good
  cases Option.some.inj (Except.ok.inj (read.symm.trans r))
  exact requires m

private theorem ofDirect (read : pathNameSource src = .ok (some s))
    (planned : MappedPathSet.stored src s (if force then 15 else 29) (visible raw) true (some raw) = .ok result) (good : Good s raw force result)
    (valid : checkRaw src s raw force result = .ok result) (nul : raw.data.contains 0 = true)
    (present : hasRequestRole s raw = true)
    (required : Required s raw force) (ordinary : Except String ByteArray) :
    ∃ out, chooseRawSet src (some s) raw force ordinary = .ok out ∧ src ≠ out ∧ Good s raw force out ∧ checkRaw src s raw force out = .ok out := by
  have sourceFails : ∃ e, checkRaw src s raw force src = .error e := by
    cases eq : checkRaw src s raw force src with
    | error e => exact ⟨e,rfl⟩
    | ok x =>
      obtain ⟨rfl,h⟩ := goodOfCheck eq
      exact False.elim (different read required h rfl)
  obtain ⟨e,failed⟩ := sourceFails
  simp only [chooseRawSet,nul,ite_true,present,need,pure,Except.pure,Bind.bind,Except.bind,failed]
  cases choice : ordinary with
  | error _ => exact ⟨_,by simp [planned,valid],different read required good,good,valid⟩
  | ok x =>
    cases hc : checkRaw src s raw force x with
    | error _ => exact ⟨_,by simp [hc,planned,valid],different read required good,good,valid⟩
    | ok out =>
      obtain ⟨rfl,result⟩ := goodOfCheck hc
      exact ⟨x,by simp [hc],different read required result,result,hc⟩


abbrev Outcome (src raw : ByteArray) (force : Bool) :=
  ∃ s, pathNameSource src = .ok (some s) ∧ evidence src raw force = .ok (.registered (some s)) ∧
    ∀ (page : Option Nat) (writer : Option Nat → Except String ByteArray), ∃ out,
      (Evidence.registered (some s)).place src raw force page writer = .ok out ∧
      src ≠ out ∧ Good s raw force out ∧ retainRuntimeRelocations src out = .ok () ∧
      ObjKept src out ∧ Patchelf.CLI.PathOccurrences.check src s raw force out = .ok out

def original (src raw : ByteArray) (force : Bool) (count : Nat) :
    Except String (PLift (Outcome src raw force)) := do
  let ⟨⟨s,_⟩,read,_,plan,good,passed⟩ ← realization src raw force count
  let ⟨nul⟩ ← Patchelf.Research.Soname.demand (raw.data.contains 0 = true) "operand lacks NUL"
  let ⟨present⟩ ← Patchelf.Research.Soname.demand (hasRequestRole s raw = true) "missing counted role"
  let ⟨change⟩ ← Patchelf.Research.Soname.demand ((normalize s.meaning == someMeaning s.meaning (visible raw) force) = false) "already realized"
  let ⟨single⟩ ← Patchelf.Research.Soname.demand (multiple s = false) "multiple original path occurrences"
  let ⟨readable⟩ ← Patchelf.Research.Soname.demand
    ((s.worlds.any fun (_,rs) => rs.any fun role => role.strings.any fun (tag,text) => pathTag tag && text.isNone) = false) "unreadable old runtime path"
  have required : Required s raw force := fun eq => by rw [eq,BEq.rfl] at change; cases change
  have initial : evidence src raw force = .ok (.registered (some s)) := by
    simp [evidence,read,readable,pure,Except.pure,bind,Except.bind]
  return ⟨s,read,initial,by
    intro page writer
    obtain ⟨out,chosen,diff,effect,checked⟩ := ofDirect read plan good passed nul present required (writer page)
    obtain ⟨relocations,objects⟩ := freshKept checked diff
    refine ⟨out,?_,diff,effect,relocations,objects,?_⟩
    · simp [Evidence.place,Evidence.choose,Patchelf.CLI.PathOccurrences.choose,single,chosen,pure,Except.pure,bind,Except.bind]
    · have contains : raw.data.contains 0 = true := nul
      simp only [Patchelf.CLI.PathOccurrences.check,single,contains,checked,Bool.not_false,ite_true,pure,Except.pure,bind,Except.bind]⟩
theorem selected (admitted : (original src raw force count).isOk = true) : Outcome src raw force := by
  cases h : original src raw force count with
  | error e => simp [h,Except.isOk,Except.toBool] at admitted
  | ok x => exact x.down
end CountedStored
#print axioms CountedStored.selected
