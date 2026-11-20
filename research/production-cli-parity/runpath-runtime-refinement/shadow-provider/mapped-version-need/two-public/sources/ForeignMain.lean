import ForeignFile
import ForeignIngress

namespace Patchelf.Research.NeededPublic
open CLI Elf StoredNeeded OutputAction

/-- Only the successful reads reached in the actual IO world are fixed. -/
theorem foreign_main_at (old new c d dest : String) (x y u v src : ByteArray) (ws : Words)
    (initial w₁ w₂ w₃ entered : Void IO.RealWorld) (ss : List ClassView.Span)
    (first : operandBytes old 2 true initial = .ok x w₁)
    (second : operandBytes new 3 true w₁ = .ok y w₂)
    (third : operandBytes c 5 true w₂ = .ok u w₃) (fourth : operandBytes d 6 true w₃ = .ok v entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "") (reached : Reached src entered)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (run : NeededReplacement.foreignReplaceWithSpelling src (replacements x y u v) 4096 = .ok (emit src ws))
    (cache : (noRuntimeCache src.size).run src = .ok ((),ss)) (lic : Licensed src ws ss)
    (keep : NeededReplacement.retainForeignOperands src (emit src ws) = .ok ()) :
    main (argv old new c d dest) initial = command dest (emit src ws) entered := by
  have dst : (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),ss) := by
    simpa only [emit_size] using (noRuntimeCache src.size).replay cache (fun _ h => emit_read lic h)
  have dispatch : main (argv old new c d dest) = runFlags (argv old new c d dest) true := by
    simp only [argv,main,literal_dash,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [dispatch]
  have parsedAt : parseFlagArgs (argv old new c d dest) {} true initial =
      .ok (.files (args x y u v dest)) entered := by
    rw [parsed _ _ _ _ _ _ literal]
    change EST.bind _ _ _ = _
    simp only [EST.bind,first]
    change EST.bind _ _ _ = _
    simp only [EST.bind,second]
    change EST.bind _ _ _ = _
    simp only [EST.bind,third]
    change EST.bind _ _ _ = _
    simp only [EST.bind,fourth]
    rfl
  apply command_at old new c d dest x y u v src _ initial entered parsedAt named reached
  exact fun dbg w w' read => foreign_file_at x y u v dest dbg src _ ss ss _ _ read foreign run cache dst keep

end Patchelf.Research.NeededPublic
#print axioms Patchelf.Research.NeededPublic.foreign_main_at
