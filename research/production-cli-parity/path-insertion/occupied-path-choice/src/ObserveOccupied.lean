import OccupiedPath
import BackingLength

namespace Patchelf.Research.OccupiedPath
open Elf ClassView ProductionInsertion SourceStage

/-- Existing dense readback implies the active-prefix readback when both run from the same
    runtime segment. Complete extent follows from the successful dense row decoder. -/
theorem dense_strings {src : ByteArray} {v : View} {refs : Refs}
    (read : runtimeStrings v src = .ok refs) :
    (do let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
        let p := v.format.field src v.format.program (v.phBase i)
        let rows ← v.activeRuntimeRows src (p .address) (p .fileSize)
        fromRows v src rows) = .ok refs := by
  unfold runtimeStrings at read
  cases si : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" with
  | error err => simp [si,bind,Except.bind] at read
  | ok i =>
    let p := v.format.field src v.format.program (v.phBase i)
    simp only [si,bind,Except.bind] at read ⊢
    cases b : v.backing src (p .address) (p .fileSize) with
    | error e => change _ at read; simp only [p] at b; simp [b] at read
    | ok q =>
      have width := backing_len b
      have ok :
          (do need (q.pos == p .offset) "DYNAMIC runtime mapping differs from its file origin"
              let rows ← v.format.rows src q
              fromRows v src rows) = .ok refs := by
        simpa only [p,fromRows,bind,Except.bind,b] using read
      cases check : need (q.pos == p .offset) "DYNAMIC runtime mapping differs from its file origin" with
      | error e => simp [check,bind,Except.bind] at ok
      | ok u =>
        cases rr : v.format.rows src q with
        | error e => simp [check,rr,bind,Except.bind] at ok
        | ok rows =>
          have whole : q.len % v.format.dynamic.size = 0 := by
            apply Classical.byContradiction
            intro h
            unfold Format.rows at rr
            simp [h,bind,Except.bind] at rr
          have active := RelocationReads.activeRuntimeRows_dense (len := p .fileSize)
              (by simpa only [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (width ▸ whole))] using b) rr
          change (v.activeRuntimeRows src (p .address) (p .fileSize) >>= fromRows v src) = _
          rw [active]
          simpa only [check,rr,bind,Except.bind] using ok

theorem strings_of_dense {src : ByteArray} {a b : Refs}
    (prior : stringViews src = .ok (a,b)) : strings src = .ok (a,b) := by
  unfold stringViews at prior
  unfold strings
  cases h : view src with
  | error e => simp [h,bind,Except.bind] at prior
  | ok v =>
    cases k : v.dynamicStrings src with
    | error e => simp [h,k,bind,Except.bind] at prior
    | ok x =>
      cases r : runtimeStrings v src with
      | error e => simp [h,k,r,bind,Except.bind] at prior
      | ok y =>
        simp [h,k,r,bind,Except.bind,pure,Except.pure] at prior
        obtain ⟨rfl,rfl⟩ := prior
        have active := dense_strings r
        cases i : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" with
        | error e => simp [i,bind,Except.bind] at active
        | ok j =>
          simp only [k,i,bind,Except.bind,pure,Except.pure] at active ⊢
          split at active <;> simp_all

end Patchelf.Research.OccupiedPath
