import SourceFile

/-! The original file and request compute the assignments published by the actual quiet, one-file REPLACE-NEEDED command. -/

open Editor Editor.Dynamic CommandLaw FileReading
open private Word Word.text Word.bytes options fileEdit afterInterpreterPrint from Main
open private Image Image.ps Image.ss Image.dynamic Image.objectValues Image.operands Image.pool
  Image.strtab Image.references Image.dynamicObjects Image.editReads Reference Reference.toOperand
  Reference.name Operand Operand.role Operand.index Operand.width image readings observedAt hasProgram
  pathRetirement from Editor.Dynamic

open private withFile from SourceFile
namespace Resident
/-- Returns the two computed assignments together with their public file and observation laws. -/
def previousWrites (src : ByteArray) (old new : String) : Option {ws : Header.Writes // ResultAt src old new ws} := do
  let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
  let ⟨(resident,ws),h⟩ ← Wheel.ticket src old.toUTF8 new.toUTF8
  let ⟨fits⟩ ← verified (resident = true)
  let ⟨original,pr⟩ ← Wheel.acquire (prediction src req)
  let ⟨expected,len⟩ ← verified (original = ws ∧ ws.length = 2)
  let ⟨before,obs⟩ ← Wheel.acquire (observe src)
  let path ← (before.find? (fun n => n.1 == .dynamic 29)).map Prod.snd
  let ⟨roster,diff⟩ ← verified (tracked before = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)] ∧ before.map req ≠ before)
  let ⟨head⟩ ← verified ((Header.check src).toOption = some ())
  let ⟨uncached⟩ ← verified (cacheMarker src = false)
  have changed : Header.emit src ws ≠ src := by
    intro eq
    obtain ⟨o,pre,post⟩ := h.1.2.1
    have ident := Except.ok.inj (pre.symm.trans obs)
    rw [eq,ident,obs] at post
    exact diff (Except.ok.inj post).symm
  return ⟨ws,pr.trans (congrArg Except.ok expected),len,h.2 fits,⟨before,path,obs,roster,by
    obtain ⟨o,pre,post⟩ := h.1.2.1
    exact (Except.ok.inj (pre.symm.trans obs)) ▸ post⟩,
    h.1.2.2,fun fileName w env wr plain quiet read =>
      file fileName old new plain (okOfSome head) uncached changed h.1.1 quiet read⟩

end Resident
namespace OrderedNames
open Header
/-- The ordered assignments are obtained before publication from the source and request. -/
def previous (src : ByteArray) (old new : String) : Option {ws : Writes //
    Wheel.Delivered src (emit src ws) (replaceNeeded [(old.toUTF8,new.toUTF8)]) ∧
    ∀ (name : String) w env wr, name.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile name env = .ok src wr →
      mainBytes ((Resident.args name old new).map String.toUTF8) w = CommandLaw.writeResult name (emit src ws) wr} := do
  let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
  let ⟨(_,ws),action⟩ ← Wheel.ticket src old.toUTF8 new.toUTF8
  let ⟨head⟩ ← verified ((Header.check src).toOption = some ())
  let ⟨before,recorded⟩ ← Wheel.acquire (observe src)
  let ⟨changed⟩ ← verified (before.map req ≠ before)
  let ⟨uncached⟩ ← verified (cacheMarker src = false)
  have diff : emit src ws ≠ src := by
    obtain ⟨_,h,j⟩ := action.1.2.1
    cases Except.ok.inj (h.symm.trans recorded)
    intro e; rw [e,h] at j; exact changed (Except.ok.inj j).symm
  return ⟨ws,action.1,fun name _ _ _ plain quiet input =>
    Resident.file name old new plain (okOfSome head) uncached diff action.1.1 quiet input⟩
end OrderedNames

namespace Admission
theorem general (src : ByteArray) (old new : String) :
    (OrderedNames.previous src old new).map Subtype.val = (OrderedNames.file src old new).map Subtype.val := by
  unfold OrderedNames.previous OrderedNames.file withFile
  rcases t : Wheel.ticket src old.toUTF8 new.toUTF8 with _ | ⟨⟨resident,ws⟩,h⟩ <;>
    simp only [bind,Option.bind,verified] <;> try rfl
  repeat' first | rfl | split <;> simp_all only [Option.map_none,pure]

theorem narrow (src : ByteArray) (old new : String) :
    (Resident.previousWrites src old new).map Subtype.val = (Resident.certifiedWrites src old new).map Subtype.val := by
  unfold Resident.previousWrites Resident.certifiedWrites withFile
  rcases t : Wheel.ticket src old.toUTF8 new.toUTF8 with _ | ⟨⟨resident,ws⟩,h⟩ <;>
    simp only [bind,Option.bind,verified] <;> try rfl
  repeat' first | rfl | split <;> simp_all only [Option.map_none,Option.map_some,pure]
  all_goals grind
theorem generalResult (src : ByteArray) (old new : String) :
    OrderedNames.previous src old new = OrderedNames.file src old new :=
  (Option.map_inj_right (fun _ _ h => Subtype.ext h)).mp (general src old new)

theorem residentResult (src : ByteArray) (old new : String) :
    Resident.previousWrites src old new = Resident.certifiedWrites src old new :=
  (Option.map_inj_right (fun _ _ h => Subtype.ext h)).mp (narrow src old new)

theorem publicResult (src : ByteArray) (old new : String) :
    (Resident.previousWrites src old new).map (fun w => (⟨w.val,w.property⟩ : PLift (Resident.Result src old new))) =
      Resident.sourceFile src old new := by
  rw [residentResult]; rfl
end Admission
#print axioms Admission.general
#print axioms Admission.narrow
#print axioms Admission.generalResult
#print axioms Admission.publicResult
