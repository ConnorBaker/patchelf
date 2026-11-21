import SourceOffer
import CacheStage
import ModeFile
open Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace CacheMode
private theorem io_ok (x : α) (k : α → IO β) : (IO.ofExcept (Except.ok x : Except String α) >>= k) = k x := rfl
private theorem io_pure (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl

/-- The cache-specialized normal setter has reached the original publication of these
    particular bytes, including its subsequent startup/OS/string/IO requirements. -/
theorem reached (text : ByteArray) (dest : String) (force : Bool) (path : System.FilePath)
    (src : ByteArray) (ws : Words) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (class_ : src[4]?=some 1)
    (set : setClassPath src text force none 4096 false=.ok (emit src ws))
    (offer : (faithfulMode (ModeCommand.request text dest force) (ModeCommand.options dest force)
      src (emit src ws) text).map Subtype.val=.ok (emit src ws))
    (rel : retainRuntimeRelocations src (emit src ws)=.ok ()) :
    flagFile (ModeCommand.request text dest force) (ModeCommand.options dest force) path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathFile (ModeCommand.request text dest force) (ModeCommand.options dest force) path src (emit src ws)) w₁ := by
  rw [ModeCommand.flag_reached _ _ _ _ _ _ _ _ read class_ set]
  have arg : (ModeCommand.request text dest force).pathValue "--set-rpath"=some text := by
    cases force <;> rfl
  have choice := cache_choice _ _ _ _ _ arg offer
  unfold publishPathOrNeeded
  cases old : cachePublication src (emit src ws) (fun _ => .error "") with
  | ok result =>
    rw [old] at choice
    have same : result=emit src ws := Except.ok.inj choice
    simp only [same,io_ok]
    cases force <;> simp [ModeCommand.request,FlagArgs.editsSearchPath,FlagArgs.pathValue,FlagArgs.has,
      List.lookup,io_ok,io_pure,rel]
  | error why =>
    simp only [arg,offer,Except.mapError,io_ok]
    cases force <;> simp [ModeCommand.request,FlagArgs.editsSearchPath,FlagArgs.pathValue,FlagArgs.has,
      List.lookup,io_ok,io_pure,rel]
end CacheMode
#print axioms CacheMode.reached
