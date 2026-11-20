import Patchelf.CLI.Flags
namespace Patchelf.Research.FittingCommand
open Elf CLI
def args (text : ByteArray) (dest : String) (files : Array String) : FlagArgs :=
  {values := [("--output",.inl dest),("--set-rpath",.inr text)],files}

private theorem pure_bind' (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem bind_pure' (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem try_pure' (x : α) (f : IO.Error → IO α) :
    (tryCatch (pure x : IO α) f) = pure x := rfl

theorem preferred (text : ByteArray) (dest : String) (files : Array String)
    (opts : Options) (path : System.FilePath) (src out : ByteArray)
    (roles : ClassView.PathNameSource)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (source : ClassView.pathNameSource src = .ok (some roles))
    (ordinary : ordinaryPathOutput (args text dest files) opts src true = pure out)
    (effect : PathOccurrences.check src roles text opts.forceRpath out = .ok out)
    (w₀ w₁ : Void IO.RealWorld) (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile (args text dest files) opts path w₀ =
      (publishPathOrNeeded (args text dest files) opts path src out : IO Unit) w₁ := by
  have check : PathOccurrences.checkOrRepair src roles text opts.forceRpath out = .ok out := by
    simp [PathOccurrences.checkOrRepair,effect]
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  simp only [args] at ordinary ⊢
  simp [FlagArgs.has,FlagArgs.pathValue,List.lookup,native,ordinary,source,check,IO.ofExcept,
    pure_bind',bind_pure',try_pure']
end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.preferred
