import CStringFusion
import SymbolCells
namespace ElfDenotation.Growth
open Growth.FormatSpec ScalarDescriptionProbe LocalRoles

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

private def checkedText (v : Except String (List UInt8)) (ok : ∀ l, v = .ok l → ∀ b ∈ l, b ≠ 0) :
    Except String RoleCore.Text := do
  let x ← MonadAttach.attach v
  return ⟨x.val,ok x.val x.property⟩

def readTextFused (source : Buffer) (base size index : Nat) : Except String RoleCore.Text :=
  checkedText (cstringValue source base size index) (fun _ e => RoleCore.cstring_clean ((cstring_value_eq ..).trans e))

theorem readText_eq_fused (source : Buffer) (base size index : Nat) :
    RoleCore.readText source base size index = readTextFused source base size index := by
  change checkedText _ (fun _ h => RoleCore.cstring_clean h) = checkedText _ _
  congr 1
  exact cstring_value_eq ..

open SymbolObservation in
def readCellFused (source : Buffer) (order : ByteOrder) (pool size offset : Nat) : Except String Cell := do
  let raw ← ((GrowRead.readSpan (⟨offset⟩ : Span 24)).run source).value
  let (index,rest) := rowEquiv order raw
  let text ← readTextFused source pool size index.toNat
  return ⟨index,rest,text⟩

theorem readCell_eq_fused (source : Buffer) (order : ByteOrder) (pool size offset : Nat) :
    SymbolObservation.readCell source order pool size offset = readCellFused source order pool size offset := by
  unfold SymbolObservation.readCell readCellFused
  simp only [readText_eq_fused]

def readCellsFused (source : Buffer) (order : ByteOrder) (pool size offset count : Nat) :=
  (List.range count).mapM fun i => readCellFused source order pool size (offset+i*24)

theorem readCells_eq_fused (source : Buffer) (order : ByteOrder) (pool size offset count : Nat) :
    SymbolObservation.readCells source order pool size offset count = readCellsFused source order pool size offset count := by
  simp only [SymbolObservation.readCells,readCellsFused,readCell_eq_fused]
end ElfDenotation.Growth
