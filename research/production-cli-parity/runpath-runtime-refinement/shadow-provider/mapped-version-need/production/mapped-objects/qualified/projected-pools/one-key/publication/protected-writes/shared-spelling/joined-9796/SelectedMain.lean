import SelectedOne
import PublishableChoice
import ForeignFile
import ForeignIngress

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded NeededReplacement OutputAction VersionWord.Joint

def literalOne (old new dest : String) : List String :=
  ["--replace-needed", old, new, "--output", dest, "input.elf"]

private theorem single (x y : ByteArray) : replacements x y x y = [(x,y)] := by
  have h : (x == x) = true := by cases x with | mk a => exact beq_self_eq_true a
  simp [replacements,bne,h]

private theorem parsedOne (old new dest : String) (literal : dest.startsWith "@" = false) :
    parseFlagArgs (literalOne old new dest) {} true = (do
      let x ← operandBytes old 2 true
      let y ← operandBytes new 3 true
      return .files (args x y x y dest)) := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp [literalOne,args,single,parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literal,
    FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]

theorem publicOne {old new dest : String} {x y src : ByteArray}
    {start w entered : Void IO.RealWorld}
    (rawOld : operandBytes old 2 true start = .ok x w)
    (rawNew : operandBytes new 3 true w = .ok y entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (read : Reached src entered)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (ready : Selected src x y) :
    ∃ raw out, foreignReplaceWithSpelling src [(x,y)] 4096 = .ok raw ∧
      cachePublication src raw (replacementAlternative (args x y x y dest) src) = .ok out ∧
      (∃ spans, (noRuntimeCache out.size).run out = .ok ((),spans)) ∧
      Accepts src out ready.role [(x,y)] (ready.obs.1.map (action [(x,y)]),ready.obs.2) ∧
      main (literalOne old new dest) start = commandAction (writeOutput ⟨dest⟩ out) entered := by
  obtain ⟨raw,ran,first⟩ := ready.first 4096
  obtain ⟨_,sourceCache⟩ := ready.beforeCache
  obtain ⟨_,otherCache⟩ := ready.safeCache
  have fallback : replacementAlternative (args x y x y dest) src () = .ok ready.fallback := by
    unfold replacementAlternative
    simp only [ready.elected,okBind,ready.original,
      show (args x y x y dest).replacements = replacements x y x y from rfl,single,ready.other]
    rfl
  obtain ⟨out,selected,which,cache⟩ := publishable (raw:=raw) foreign sourceCache otherCache fallback
  have effect : Accepts src out ready.role [(x,y)] (ready.obs.1.map (action [(x,y)]),ready.obs.2) := by
    rcases which with h | h
    · exact h ▸ first
    · exact h ▸ ready.realized
  refine ⟨raw,out,ran,selected,cache,effect,?_⟩
  have dispatch : main (literalOne old new dest) = runFlags (literalOne old new dest) true := by
    simp only [literalOne,main,literal_dash,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [dispatch]
  refine parsed_action_at _ rfl dest x y x y src _ _ _ ?_ named read ?_
  · rw [parsedOne _ _ _ literal]
    change EST.bind _ _ _ = _
    simp only [EST.bind,rawOld]
    change EST.bind _ _ _ = _
    simp only [EST.bind,rawNew]; rfl
  · intro dbg p q hit
    exact foreign_file_then _ _ _ _ _ _ _ _ _ _ _ hit foreign (by rw [single]; exact ran) (publish_foreign _ _ _ _ _ _ _ _ _ _ selected effect.2.2 ready.nonMips)
end Patchelf.Research.NeededPublic
#print axioms Patchelf.Research.NeededPublic.publicOne

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded NeededReplacement VersionWord.Joint OutputAction
theorem selected_main (rawOld : operandBytes old 2 true start = .ok x w)
    (rawNew : operandBytes new 3 true w = .ok y entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (read : Reached src entered) (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (admitted : (selectOne src x y).isOk = true) :
    ∃ role obs raw out, MappedRequirements.elect src = .ok (some role) ∧ interpret src = .ok obs ∧
      foreignReplaceWithSpelling src [(x,y)] 4096 = .ok raw ∧
      cachePublication src raw (replacementAlternative (args x y x y dest) src) = .ok out ∧
      (∃ spans, (noRuntimeCache out.size).run out = .ok ((),spans)) ∧
      Accepts src out role [(x,y)] (obs.1.map (action [(x,y)]),obs.2) ∧
      main (literalOne old new dest) start = commandAction (writeOutput ⟨dest⟩ out) entered := by
  cases h : selectOne src x y with
  | error e => simp [h,Except.isOk,Except.toBool] at admitted
  | ok ready =>
    obtain ⟨raw,out,law⟩ := publicOne rawOld rawNew literal named read foreign ready
    exact ⟨_,_,raw,out,ready.elected,ready.original,law⟩
end Patchelf.Research.NeededPublic
#print axioms Patchelf.Research.NeededPublic.selected_main
