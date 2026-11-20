import ModePublication
set_option linter.unusedSimpArgs false
open Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView
namespace OriginalComparison.ForceCLI
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
attribute [local irreducible] pathNameSource PathOccurrences.evidence publishPathOrNeeded ordinaryPathOutput
private theorem pureBind (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl
private theorem bindPure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem tryNone (e : IO.Error) (x : α) :
    (tryCatch (throw e : IO α) fun _ => pure x) = pure x := rfl
private theorem throwBind (e : IO.Error) (f : α → IO β) :
    ((throw e : IO α) >>= f) = throw e := rfl
private theorem identityFlags (text : ByteArray) (d : String) (files : Array String) (out : ByteArray) :
    foreignPathFlags (args text d files) out = pure out := by rfl

/-- Fall through the failed ordinary candidate, then publish the registered class replacement.
The fallback's diagnostic precedes the file write even for a literal operand. -/
theorem registeredFallback (text : ByteArray) (dest : String) (files : Array String)
    (dbg : Bool) (path : System.FilePath) (src out : ByteArray) (s : PathNameSource)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (seen : pathNameSource src = .ok (some s))
    (ordinary : ordinaryPathOutput (args text dest files) (singleOptions dest dbg) src true = pure src)
    (refused : PathOccurrences.checkOrRepair src s text true src = .error why)
    (place : (do (← PathOccurrences.evidence src text true).place src text true none (fun p => setClassPath src text true none (p.getD 4096) false)) = .ok out)
    (par : (parse src).isOk = true) (valid : validateBytes out = .ok ())
    (cache : ((view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty) = true)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile path w = .ok src w') :
    flagFile (args text dest files) (singleOptions dest dbg) path w =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathOrNeeded (args text dest files) (singleOptions dest dbg) path src out) w' := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w = _
  simp only [EST.bind,read]
  simp only [args,singleOptions] at ordinary ⊢
  simp [Except.isOk,Except.toBool] at par
  simp [FlagArgs.has,FlagArgs.pathValue,FlagArgs.value,FlagArgs.bytesValue,FlagArgs.byteStrings,
    List.lookup,native,ordinary,seen,refused,singleOptions,IO.ofExcept,pureBind,throwBind,tryNone,
    place,par,valid,Except.isOk,Except.toBool,cache,foreignPathFlags,replaceForeignNeeded,bindPure]
end OriginalComparison.ForceCLI
