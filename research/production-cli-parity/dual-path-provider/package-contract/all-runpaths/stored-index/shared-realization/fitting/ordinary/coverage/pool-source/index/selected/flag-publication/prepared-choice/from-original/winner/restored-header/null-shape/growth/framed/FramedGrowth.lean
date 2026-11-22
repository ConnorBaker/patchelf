import RestoreGrow
import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
namespace RestoreGrow
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem valid_prefix (pre : out.extract 0 n=body) (valid : validateBytes body=.ok ()) :
    validateBytes out=.ok () := by
  have parts := valid_append (out.extract n out.size) valid
  rw [←pre,ByteArray.extract_append_extract] at parts
  simpa using parts

theorem framed (bodyValid : validateBytes body=.ok ())
    (selected : framedPathFile? src body n e text force=some out) : validateBytes out=.ok () := by
  apply valid_prefix (n:=n) (body:=body) _ bodyValid
  unfold framedPathFile? at selected
  obtain ⟨v,_,tail⟩ := Option.bind_eq_some_iff.mp selected
  generalize (e.dynamic.getD #[]).filter (·.isRpathish) = xs at tail
  obtain ⟨ys⟩ := xs
  cases ys with
  | nil => contradiction
  | cons row ys =>
    cases ys with
    | nil =>
      change (do let (_,some slot) ← exclusiveSlotAt? src e v row none (some text) | none
                 guard (text.size ≤ slot.stop)
                 let val ← (slot.convert (if force then 15 else 29)).toOption
                 guard (val.extract 0 n == body)
                 return val)=some out at tail
      obtain ⟨⟨bounds,slot⟩,_,rest⟩ := Option.bind_eq_some_iff.mp tail
      cases slot with
      | none => contradiction
      | some slot =>
        obtain ⟨_,_,conv⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨x,_,last⟩ := Option.bind_eq_some_iff.mp conv
        change (do guard (x.extract 0 n == body); return x)=some out at last
        by_cases h : x.extract 0 n=body
        · simpa [guard,h] using congrArg (fun z => (z.map fun b => b.extract 0 n)) last.symm
        · simp [guard,h] at last; contradiction
    | cons _ _ => contradiction

theorem framed_getD (bodyValid : validateBytes body=.ok ()) (restoredValid : validateBytes restored=.ok ()) :
    validateBytes ((framedPathFile? src body n e text force).getD restored)=.ok () := by
  cases selected : framedPathFile? src body n e text force with
  | none => exact restoredValid
  | some out => exact framed bodyValid selected
end RestoreGrow
#print axioms RestoreGrow.framed
