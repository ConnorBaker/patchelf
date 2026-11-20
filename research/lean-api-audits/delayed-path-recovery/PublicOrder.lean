import Patchelf.CLI.PathOccurrences
import Law
namespace Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView
def Evidence.oldPlace (resource : Evidence) (src raw : ByteArray) (force : Bool)
    (explicit : Option Nat) (writer : Option Nat → Except String ByteArray) :
    Except String ByteArray := do
  let ordinary := writer explicit
  match resource.choose src raw force ordinary with
  | .ok bytes => return bytes
  | .error first =>
    let .registered (some roles) := resource | throw first
    let .ok previous := ordinary | throw first
    if let .ok fixed := PathVersionPlacement.repair src roles previous (check src roles raw force) then
      return fixed
    if explicit.isSome then throw first
    let .ok (some placed) := pathNameSource previous | throw first
    if placed.worlds.map Prod.fst == roles.worlds.map Prod.fst then throw first
    for page in (roles.worlds.map Prod.fst).mergeSort do
      if page > 4096 then
        if let .ok bytes := writer (some page) >>= check src roles raw force then return bytes
    throw first

private def earlier (src raw : ByteArray) (force : Bool) (explicit : Option Nat) (writer : Option Nat → Except String ByteArray) (roles : PathNameSource) (first : String) : Except String ByteArray := do
  let ordinary := writer explicit
  let .ok previous := ordinary | throw first
  if let .ok fixed := PathVersionPlacement.repair src roles previous (check src roles raw force) then
    return fixed
  if explicit.isSome then throw first
  let .ok (some placed) := pathNameSource previous | throw first
  if placed.worlds.map Prod.fst == roles.worlds.map Prod.fst then throw first
  for page in (roles.worlds.map Prod.fst).mergeSort do
    if page > 4096 then
      if let .ok bytes := writer (some page) >>= check src roles raw force then return bytes
  throw first
private theorem default_eq (src s t f w) : MappedPathSet.chooseSet src (some s) t f w =
    MappedPathSet.originalChoice src (some s) t f w := by
  have h := MappedPathSet.same_or_exhausted src s t f w (fun e _ => .error e)
  cases he : MappedPathSet.originalChoice src (some s) t f w <;> rw [he] at h
  · obtain ⟨_,h⟩ := h
    exact h
  · exact h

attribute [local irreducible] PathVersionPlacement.repair check pathNameSource MappedPathSet.chooseSet MappedPathSet.check

private theorem baseline (src raw f p writer r) :
    Evidence.oldPlace (.registered (some r)) src raw f p writer =
      ((Evidence.registered (some r)).choose src raw f (writer p)).tryCatch (earlier src raw f p writer r) := by
  simp only [Evidence.oldPlace,earlier,Except.tryCatch]
  cases (Evidence.registered (some r)).choose src raw f (writer p) <;> rfl

theorem earlier_success (src raw f p writer r out)
    (h : Evidence.oldPlace r src raw f p writer = .ok out) :
    Evidence.place r src raw f p writer = .ok out := by
  cases r with
  | memoryIdentity => exact h
  | separateDebug => exact h
  | registered opt =>
    cases opt with
    | none =>
      unfold Evidence.oldPlace at h
      unfold Evidence.place
      cases he : (Evidence.registered none).choose src raw f (writer p) <;> simp [he] at h ⊢
      exact Except.ok.inj h
    | some r =>
      rw [baseline] at h
      unfold Evidence.place
      dsimp only
      by_cases hm : (multiple r || raw.data.contains 0) = true
      · simp only [hm,if_true,bind_pure]
        simpa only [earlier,pure_bind,bind_pure] using h
      · simp only [if_neg hm,pure_bind]
        have a : multiple r = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hm)).1
        have b : raw.data.contains 0 = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hm)).2
        unfold Evidence.choose choose MappedPathSet.chooseRawSet at h
        simp only [a,b,Bool.false_eq_true,if_false,default_eq] at h
        generalize hg : MappedPathSet.originalChoice src (some r) raw f (writer p) = prior at h
        let k (first : String) (pending : List ByteArray) :=
          (earlier src raw f p writer r first).orElseLazy fun _ => do
            for out in pending do
              if let .ok fixed := PathVersionPlacement.repair src r out (check src r raw f) then return fixed
            throw first
        change MappedPathSet.chooseSet src (some r) raw f (writer p) k = .ok out
        have e := MappedPathSet.same_or_exhausted src r raw f (writer p) k
        rw [hg] at e
        cases prior with
        | ok x => exact e.trans h
        | error err =>
          obtain ⟨xs,eq⟩ := e
          rw [eq]
          change (earlier src raw f p writer r err).orElseLazy _ = _
          change earlier src raw f p writer r err = .ok out at h
          rw [h]
          rfl
end Patchelf.CLI.PathOccurrences
