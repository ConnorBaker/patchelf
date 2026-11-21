import ModeDispatch
import Patchelf.CLI.Flags
namespace ModeCommand
open Patchelf Elf CLI
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem except_ok_bind (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
private theorem except_pure (x : α) : (pure x : Except String α) = .ok x := rfl
private theorem io_pure_bind (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl

def request (text : ByteArray) (dest : String) (force : Bool) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [],
   values := [("--set-rpath",.inr text),("--output",.inl dest)]}
def options (dest : String) (force : Bool) : Options :=
  {outputPath := some ⟨dest⟩,forceRpath := force}

set_option maxHeartbeats 2000000 in
/-- The actual bare foreign setter reaches its real publication action.
The set equation is discharged by the source constructor, not checked here. -/
theorem flag_reachedAt (text : ByteArray) (dest : String) (force : Bool) (path : System.FilePath)
    (src out : ByteArray) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (foreign : src[4]?=some 1)
    (set : ClassView.setClassPath src text force none 4096 false=.ok out) (files : Array String) (debug : Bool) :
    flagFile {request text dest force with files} {options dest force with debug} path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathOrNeeded {request text dest force with files} {options dest force with debug} path src out) w₁ := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  cases force <;>
    simp [request,options,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.pathValue,
      FlagArgs.byteStrings,FlagArgs.value,List.lookup,foreign,set,
      foreignPathFlags,replaceForeignNeeded,classDynamicFlags,io_pure_bind,io_bind_pure,except_pure,except_ok_bind
      ]

theorem flag_reached (text : ByteArray) (dest : String) (force : Bool) (path : System.FilePath)
    (src out : ByteArray) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (foreign : src[4]?=some 1)
    (set : ClassView.setClassPath src text force none 4096 false=.ok out) :
    flagFile (request text dest force) (options dest force) path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathOrNeeded (request text dest force) (options dest force) path src out) w₁ :=
  flag_reachedAt text dest force path src out w₀ w₁ read foreign set #[] false

#print axioms flag_reached
end ModeCommand
