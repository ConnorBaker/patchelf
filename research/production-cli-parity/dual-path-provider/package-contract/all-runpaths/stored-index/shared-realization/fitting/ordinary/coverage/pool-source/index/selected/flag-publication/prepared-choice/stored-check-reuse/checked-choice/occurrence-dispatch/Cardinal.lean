module
public import Lengths
public import Grows
public import Every
public import Obstruction
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI.PathOccurrences
namespace OccurrenceOrder
abbrev many (r : PathNameRole) := decide ((paths r.strings).size > 1)

theorem consistent {src v r linked raw force rows} (ro : roleGoal src v r linked raw force = .ok rows)
    (e : normalized rows = requested raw force r.strings) : many r = false := by
  by_cases hm : (paths r.strings).size > 1
  case neg => simp [many, hm]
  have a := shortOfMany _ hm raw force
  have b := grows ro
  have c := congrArg Array.size e
  rw [normSize] at c
  omega

theorem incompatible {src s raw force} (manyRoles : multiple s = true) :
    goal src s raw force ≠ .ok (setMeaning s.meaning raw force) := by
  intro h
  simp only [goal, manyRoles, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
    pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i input₁ roles linkedH input₂ worlds worldH
  replace h := Except.ok.inj h
  have sl : s.linked.any many = false := by
    apply everyArray (new := normalized) (old := fun r => requested raw force r.strings)
      (fun _ _ => consistent) linkedH
    simpa [normalize, mapStrings, setMeaning, requestMeaning, PathNameSource.meaning,
      normalized, requested, Function.comp_def] using congrArg PathNameMeaning.linked h
  have sw : s.worlds.any (fun (_,rs) => rs.any many) = false := by
    apply every (new := fun (p : Nat × List PathStrings) => (p.1,p.2.map normalized))
      (old := fun (p : Nat × List PathNameRole) => (p.1,p.2.map fun r => requested raw force r.strings))
      (op := fun (p : Nat × List PathNameRole) => do
        pure (p.1, ← p.2.mapM fun r => roleGoal src s.view r false raw force)) _ worldH
    · simpa [normalize, mapStrings, setMeaning, requestMeaning, PathNameSource.meaning,
        normalized, requested, Function.comp_def] using congrArg PathNameMeaning.worlds h
    · intro a b scan equal
      cases scanR : a.2.mapM (fun r => roleGoal src s.view r false raw force) <;>
        simp [scanR, bind, Except.bind, pure, Except.pure] at scan
      subst b
      exact every (fun _ _ => consistent) scanR (congrArg Prod.snd equal)
  simp only [multiple, sl, sw] at manyRoles
  contradiction

theorem impossible {src raw : ByteArray} {s : PathNameSource} {force : Bool}
    (out : Checked src s raw force) (hm : multiple s = true) (hn : raw.data.contains 0 = false) :
    (Patchelf.CLI.PathOccurrences.check src s raw force out.val).isOk = false := by
  rw [residual out hm hn]
  cases q : goal src s raw force with
  | error => rfl
  | ok m =>
    cases eq : (setMeaning s.meaning raw force == m) with
    | false => exact eq
    | true => exact False.elim (incompatible hm (q.trans (congrArg Except.ok (eq_of_beq eq).symm)))
