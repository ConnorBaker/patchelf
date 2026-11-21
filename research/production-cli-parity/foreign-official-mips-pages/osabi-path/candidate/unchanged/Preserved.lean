import Prior
import Header
import Matchers
open Patchelf Patchelf.Elf
namespace Patchelf.CLI
set_option maxHeartbeats 1600000
set_option smartUnfolding false

theorem step_bind (v : ClassView.View) (input : ByteArray) (code : UInt8)
    (k : ByteArray → IO α) :
    (IO.ofExcept (setClassOsAbi v input code) >>= k) =
    (if code != input[7]! then do
       let cell := ClassView.Span.mk 7 1
       unless !v.pht.overlaps cell && !v.sht.overlaps cell && v.exclusive cell do
         throw (IO.userError "EI_OSABI overlaps another ELF record")
       k (input.set! 7 code)
     else k input) := by
  rw [OsAbiCheck.standalone]
  by_cases h : (code != input[7]!) = true
  · by_cases lic : (!v.pht.overlaps ⟨7,1⟩ && !v.sht.overlaps ⟨7,1⟩ && v.exclusive ⟨7,1⟩) = true
    · simp only [h,lic,if_true,IO.ofExcept]; rfl
    · simp only [h,lic,if_true,IO.ofExcept]; rfl
  · simp only [h,IO.ofExcept]; rfl

theorem old_actions (a : FlagArgs) (input : ByteArray) :
    classActions a input = baselineActions a input := by
  simp only [classActions,baselineActions,step_bind]
  rfl
private theorem io_pure_bind (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl

theorem unaffected (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (outside : a.value "--set-os-abi" = none ∨ a.pathValue "--set-rpath" = none) :
    flagFile a opts path = baselineFile a opts path := by
  have actions : classActions = baselineActions := funext fun a => funext (old_actions a)
  unfold flagFile baselineFile
  rw [← actions]
  apply congrArg (fun k : ByteArray → IO Unit => (IO.FS.readBinFile path >>= k))
  funext input
  rcases outside with h | h
  · rw [h]
    simp (config := {zeta := false}) only [ite_self, io_pure_bind] <;> expand_matchers <;> rfl
  · rw [h]
    cases a.value "--set-os-abi" <;>
      simp (config := {zeta := false}) only [ite_self, io_pure_bind] <;> expand_matchers <;> rfl
end Patchelf.CLI
