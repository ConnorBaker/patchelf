import Slot
open Editor Editor.Header Editor.Dynamic Fit.Local
set_option linter.unusedSimpArgs false
open private Image Image.mk Image.ss Image.ps Image.dynamic Image.strtab Image.pool Image.active Image.operands Image.references Image.editReads Image.dynamicObjects Image.names geometryQuery Image.objectValues
  Operand Operand.role Operand.index Operand.width Reference Reference.toOperand Reference.name Row Row.tag Row.value
  pathRetirement withPath require image hasProgram unique programFor stringTag Role.isPath from Editor.Dynamic
deriving instance DecidableEq for Area, Entry
open private refsIn from Roster
open private need checked present role idx qualifyNamed inside pathPair from Slot
namespace Fit
-- ORIGINAL-QUALIFIER
theorem qualifier_eq (src : ByteArray) (text : String) : oldQualify src text = qualify src text := by
  change oldQualify src text = (fun a => ⟨Header.emit src a.val, a.property⟩) <$> fittingWrites src text
  unfold oldQualify fittingWrites
  simp only [map_bind, map_pure]
  rfl
#print axioms qualifier_eq
end Fit
