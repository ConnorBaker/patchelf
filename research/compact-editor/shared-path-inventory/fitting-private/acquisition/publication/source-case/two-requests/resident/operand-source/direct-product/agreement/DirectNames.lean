import DirectGeometry
import NumericSource
import SourceFile
open Editor Header Dynamic Acquisition VersionOptic
open private Image Image.mk Image.ss Image.ps Image.metadata Image.load Image.dynamic Image.pointer Image.length Image.active Image.strtab Image.pool
  Reference Reference.mk Operand Operand.index image geometryQuery readings
  Image.operandTable Image.operandAbi Image.symbolOperands Image.versionOperandsAt Image.dynamicOperands Image.operandQuery Image.operands Image.references versionOperands from Editor.Dynamic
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

end VersionPermission
namespace FileMeaning
private def withImage (g : Section.Table × Section.Table → Reading Image) (b : ByteArray) := do
  let tables ← readDirectory b
  let v ← (g tables).run.run b
  return Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v) (Image.dynamic v)
    (Image.pointer v) (Image.length v) (Image.active v) ((Image.strtab v).file.bytes b)

private def withRefs (query : Image → Nat → Reading (List Operand)) (v : Image) (b : ByteArray) :
    Except String (List Reference) := do
  (← (query v b.size).run.run b).mapM fun op => return Reference.mk op (← StringPool.lookup (Image.pool v) (Operand.index op))

private def stagedQuery := VersionPermission.whole Versions.wordQuery

private def namesWith (get : ByteArray → Except String Image) (refs : Image → ByteArray → Except String (List Reference))
    (b : ByteArray) : Except String Observations := do
  return readings (←refs (←get b) b)

private def planWith (get : ByteArray → Except String Image) (refs : Image → ByteArray → Except String (List Reference))
    (src : ByteArray) (request : Request) : Except String Writes := do
  let v ← get src
  return (← refs v src).foldl (Resident.writes (format src) request (Resident.winner (Image.pool v) request)) []


theorem directNames (b : ByteArray) :
    observe b = namesWith (withImage NeededGeometry.factored) (withRefs stagedQuery) b := rfl
theorem directPrediction (b : ByteArray) (r : Request) :
    Resident.prediction b r = planWith (withImage NeededGeometry.factored) (withRefs stagedQuery) b r := rfl
end FileMeaning
#print axioms FileMeaning.directPrediction
