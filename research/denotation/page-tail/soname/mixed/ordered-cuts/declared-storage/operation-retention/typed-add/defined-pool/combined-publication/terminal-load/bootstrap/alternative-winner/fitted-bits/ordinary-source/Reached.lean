import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace LicensedFitting
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
/-- Selection and the initial read determine the remaining IO action, including
    failures of the selected destination write, chmod and warning. -/
theorem reached (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (hint : ByteArray → List Span) (src text : ByteArray) (v : AcceptedFile opts src)
    (recognized : movablePath? a opts src = some text)
    (prepared : fittedWithReads a opts src text (hint src) = .ok v)
    (w₀ w₁ : Void IO.RealWorld) (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile a opts path (some hint) w₀ = writeAccepted a opts path src v w₁ := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read,recognized,prepared]
  change EST.bind (writeAccepted a opts path src v) _ w₁ = _
  cases h : writeAccepted a opts path src v w₁ <;> simp only [EST.bind,h] <;> rfl
end LicensedFitting
#print axioms LicensedFitting.reached
