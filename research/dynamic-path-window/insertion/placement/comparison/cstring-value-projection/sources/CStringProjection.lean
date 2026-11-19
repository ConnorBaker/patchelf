import CStringFusion
import GrowthReadLaws
import ElfFoundation
namespace ElfDenotation.Growth
open ScalarDescriptionProbe

def cstringAtFused (base size index : Nat) : GrowRead (List UInt8) := do
  GrowRead.require (index < size) "string reference outside DT_STRSZ"
  let bytes ← GrowRead.readSpan (⟨base+index⟩ : Span (size-index))
  let text := CStringFusion.fused (size-index) bytes
  GrowRead.require (text.length < size-index) "unterminated dynamic string"
  return text

theorem cstringAt_eq_fused (base size index : Nat) :
    cstringAt base size index = cstringAtFused base size index := by
  simp only [cstringAt,cstringAtFused,CStringFusion.fused_eq,CStringFusion.original,
    cstringBytes,List.length_map,List.length_finRange]

/-- The caller requests the Except value, so even a successful string need not
materialize the full access-trace list for the validated suffix. -/
def cstringValue (source : Buffer) (base size index : Nat) : Except String (List UInt8) := do
  require (index < size) "string reference outside DT_STRSZ"
  require (base+index+(size-index) ≤ source.size) "span exceeds file"
  let text := CStringFusion.fused (size-index) (fun i => source.byte (base+index+i.val))
  require (text.length < size-index) "unterminated dynamic string"
  return text

theorem cstring_value_eq (source : Buffer) (base size index : Nat) :
    ((cstringAt base size index).run source).value = cstringValue source base size index := by
  rw [cstringAt_eq_fused]
  by_cases ended : (CStringFusion.fused (size-index) (fun i => source.byte (base+index+i.val))).length < size-index <;>
    by_cases inside : index < size <;>
    by_cases fits : base+index+(size-index) ≤ source.size <;>
    simp [cstringAtFused,cstringValue,GrowRead.value_bind_def,GrowRead.require,GrowRead.fail,GrowRead.pure,
      GrowRead.readSpan,Span.Fits,require,inside,fits,ended,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

end ElfDenotation.Growth
