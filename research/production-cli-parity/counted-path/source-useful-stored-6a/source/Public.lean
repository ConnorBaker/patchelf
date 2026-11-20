import Realize
import ChoiceLaw
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace CountedStored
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
    by_cases saved : t.linked.all (linkedStored raw) = true
    · have yes := saved
      unfold linkedStored at yes
      simp only [yes,need,ite_true,pure,Except.pure] at h
      cases h
      exact ⟨rfl,t,seen,eq_of_beq mean,eq_of_beq policy,saved⟩
    · unfold linkedStored at saved
      simp [saved,need] at h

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
    (planned : rawSpelling src s raw force = .ok result) (good : Good s raw force result)
    (valid : checkRaw src s raw force result = .ok result) (nul : raw.data.contains 0 = true)
    (present : (!s.linked.isEmpty || s.worlds.any (fun (_,rs) => !rs.isEmpty)) = true)
    (required : Required s raw force) (ordinary : Except String ByteArray) :
    ∃ out, chooseRawSet src (some s) raw force ordinary = .ok out ∧ src ≠ out ∧ Good s raw force out := by
  have sourceFails : ∃ e, checkRaw src s raw force src = .error e := by
    cases eq : checkRaw src s raw force src with
    | error e => exact ⟨e,rfl⟩
    | ok x =>
      obtain ⟨rfl,h⟩ := goodOfCheck eq
      exact False.elim (different read required h rfl)
  obtain ⟨e,failed⟩ := sourceFails
  simp only [chooseRawSet,nul,ite_true,present,need,pure,Except.pure,Bind.bind,Except.bind,failed]
  cases choice : ordinary with
  | error _ => exact ⟨_,by simp [planned,valid],different read required good,good⟩
  | ok x =>
    cases hc : checkRaw src s raw force x with
    | error _ => exact ⟨_,by simp [hc,planned,valid],different read required good,good⟩
    | ok out => exact ⟨out,by simp [hc],different read required (goodOfCheck hc).2,(goodOfCheck hc).2⟩

abbrev Outcome (src raw : ByteArray) (force : Bool) :=
  ∃ s, pathNameSource src = .ok (some s) ∧ ∀ ordinary : Except String ByteArray,
    ∃ out, chooseRawSet src (some s) raw force ordinary = .ok out ∧ src ≠ out ∧ Good s raw force out

def original (src raw : ByteArray) (force : Bool) (count : Nat) :
    Except String (PLift (Outcome src raw force)) := do
  let ⟨⟨s,_⟩,read,_,plan,good,passed⟩ ← realization src raw force count
  let ⟨nul⟩ ← require (raw.data.contains 0 = true)
  let ⟨present⟩ ← require ((!s.linked.isEmpty || s.worlds.any (fun (_,rs) => !rs.isEmpty)) = true)
  let ⟨change⟩ ← require ((normalize s.meaning == someMeaning s.meaning (visible raw) force) = false)
  have required : Required s raw force := fun eq => by rw [eq,BEq.rfl] at change; cases change
  return ⟨s,read,ofDirect read plan good passed nul present required⟩

theorem selected (admitted : (original src raw force count).isOk = true) : Outcome src raw force := by
  cases h : original src raw force count with
  | error e => simp [h,Except.isOk,Except.toBool] at admitted
  | ok x => exact x.down
end CountedStored
#print axioms CountedStored.selected
