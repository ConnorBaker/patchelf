import Admission
import GeneralNumeric
import NumericSource
open Acquisition Editor Header Dynamic VersionOptic
open private Image Image.mk Image.operandAbi Image.operandTable Image.symbolOperands Image.versionOperandsAt
  Image.dynamicOperands Image.operandQuery versionOperands Operand from Editor.Dynamic
open private emptyPool from NumericSource
open PackageOperands
namespace VersionPermission

private abbrev WordReader := Format → Nat → Nat → Nat → Nat → Bool → Reading (List (Bool × Nat × Nat))

private def versionAt (read : WordReader) (v : Image) (head : ByteArray) (size kind ptr num : Nat) : Reading (List Operand) := do
  let f := format head
  let some (sec,count) ← Image.operandTable v head f kind ptr num | return []
  let d := kind == 0x6ffffffd
  return versionOperands d (← read f size sec.file.pos sec.file.len count d)

private def whole (read : WordReader) (v : Image) (size : Nat) : Reading (List Operand) := do
  let v := emptyPool v
  let head ← fetch ⟨0,64⟩
  let f := format head
  Image.operandAbi v head f
  let syms ← Image.symbolOperands v head f
  let _ ← Image.operandTable v head f 11 6 11
  let ns ← versionAt read v head size 0x6ffffffe 0x6ffffffe 0x6fffffff
  let ds ← versionAt read v head size 0x6ffffffd 0x6ffffffc 0x6ffffffd
  return Image.dynamicOperands v f ++ syms ++ ns ++ ds

theorem product (v : Image) (size : Nat) :
    whole Versions.wordQuery v size = Image.operandQuery v size := rfl

private theorem versionTrace (b : ByteArray) (t : Area → Bool) (v : Image) (head : ByteArray) (kind ptr num : Nat) :
    inspect b t (versionAt LegacyVersions.wordQuery v head b.size kind ptr num) =
      inspect b t (versionAt Versions.wordQuery v head b.size kind ptr num) := by
  simp only [versionAt,bindSeen]
  congr 1; funext row; cases row with
  | none => rfl
  | some entry => obtain ⟨_,_⟩ := entry; simp only [bindSeen,same]

theorem wholeTrace (b : ByteArray) (t : Area → Bool) (v : Image) :
    inspect b t (whole LegacyVersions.wordQuery v b.size) = inspect b t (Image.operandQuery v b.size) := by
  rw [←product]; simp only [whole,bindSeen,versionTrace]

private theorem versionValue (b : ByteArray) (v : Image) (head : ByteArray) (kind ptr num : Nat) :
    eval b (versionAt LegacyVersions.wordQuery v head b.size kind ptr num) =
      eval b (versionAt Versions.wordQuery v head b.size kind ptr num) := by
  simp only [versionAt,evalBind]; congr 1; funext row
  cases row with
  | none => rfl
  | some entry =>
    obtain ⟨_,_⟩ := entry; simp only [evalBind]
    simp only [eval,file_versions_compat]

theorem wholeValue (b : ByteArray) (v : Image) :
    eval b (whole LegacyVersions.wordQuery v b.size) = eval b (Image.operandQuery v b.size) := by
  rw [←product]; simp only [whole,evalBind,versionValue]

theorem publicPermit (v : Image) (b : ByteArray) (i : Nat) (raw : ByteArray)
    (ok : eval b (whole LegacyVersions.wordQuery v b.size) = .ok xs) :
    (decide (i+raw.size ≤ b.size) && Fit.Local.permits (whole LegacyVersions.wordQuery v b.size).run b [(i,raw)]) =
      Fit.Local.numericPermission v b i raw := by
  have allT (t : Area → Bool) :
      ((whole LegacyVersions.wordQuery v b.size).run.spans b).all t = ((Image.operandQuery v b.size).run.spans b).all t := by
    have hv := (wholeValue b v).symm.trans ok
    simpa [inspect,ok,hv,Except.toOption] using wholeTrace b t v
  unfold Fit.Local.numericPermission Fit.Local.permits preserves
  simp only [allT]
end VersionPermission
#print axioms VersionPermission.publicPermit
