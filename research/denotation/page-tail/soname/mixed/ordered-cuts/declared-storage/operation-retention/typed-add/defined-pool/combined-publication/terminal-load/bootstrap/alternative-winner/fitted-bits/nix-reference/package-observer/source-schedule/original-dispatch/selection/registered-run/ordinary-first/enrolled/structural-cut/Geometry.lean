import Residual
open Patchelf Elf ClassView MappedPathSet CLI
namespace StructuralSet
attribute [local instance] byteArrayLawfulBEq
private def Only (b : β) (act : Except String β) := ∀ y, act = .ok y → y = b
private theorem bindOnly (x : Except String α) (f : α → Except String β) (ok : ∀ n, Only b (f n)) : Only b (x >>= f) := by
  cases x with
  | error e => intro _ h; contradiction
  | ok n => exact ok n
private theorem mapOnly (x : Except String α) : Only b ((fun _ => b) <$> x) := by
  cases x <;> intro _ h <;> first | contradiction | exact (Except.ok.inj h).symm
private theorem pureOnly : Only b (pure b) := fun _ h => (Except.ok.inj h).symm
private theorem errOnly : Only b (throw msg) := by intro _ h; contradiction

attribute [local irreducible] InitialLoadTail.fromImage InitialLoadTail.placeWith PathOccurrences.evidence
  PathOccurrences.goal pathNameSource initialObjectsAt retainObjectValues PathVersionNeeds.checkAfter

attribute [local irreducible] Only

theorem geometry (src proposed final raw : ByteArray) (dest file : String) (keep : Bool)
    (cfg : Options) (en : Nat → Bool) (wide : src[4]? = some 2) (cpu : src[18]? = some 183)
    (reg : PathOccurrences.evidence src raw cfg.forceRpath = .ok (.registered (some s)))
    (has : hasRequestRole s raw = true) (moved : proposed ≠ src)
    (success : flagBytes (OrdinaryRun.args raw dest file keep) cfg src proposed none en none = .ok final) :
    ∃ ds, InitialLoadTail.fromImage src = .ok ds ∧
      InitialLoadTail.placeWith true ds proposed = .ok final := by
  let a := OrdinaryRun.args raw dest file keep
  have startup (b) : retainStartupTable src b cfg.pageSize = .ok b := by simp [retainStartupTable,cpu];rfl
  have ck (v) : checkPathStringRoles src v (some (if cfg.forceRpath then 15 else 29,raw)) [] en = .ok () := by
    simp [checkPathStringRoles,wide];rfl
  have okbind {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
  have badbind {α β : Type} (e : String) (f : α → Except String β) : (Except.error e >>= f) = .error e := rfl
  cases h : InitialLoadTail.fromImage src with
  | error e => cases keep <;> simp [flagBytes,OrdinaryRun.args,FlagArgs.bytesValue,
      moved,List.lookup,h,badbind] at success
  | ok ds =>
    cases p : InitialLoadTail.placeWith true ds proposed with
    | error e => cases keep <;> simp [flagBytes,OrdinaryRun.args,FlagArgs.bytesValue,
        moved,List.lookup,h,okbind,p,badbind] at success
    | ok y =>
      refine ⟨ds,rfl,?_⟩
      have atY : Only y (flagBytes a cfg src proposed none en none) := by
        cases keep <;> (
          simp [a,flagBytes,OrdinaryRun.args,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,
            FlagArgs.bytesValue,FlagArgs.byteStrings,List.lookup,moved,h,p,startup,ck,okbind,reg,has]
          repeat' first
            | apply pureOnly
            | apply errOnly
            | apply mapOnly
            | apply bindOnly; intro q
            | split)
      have equal := (show ∀ b, flagBytes a cfg src proposed none en none = .ok b → b = y from by unfold Only at atY; exact atY) _ success
      exact p.trans (congrArg Except.ok equal.symm)
end StructuralSet
