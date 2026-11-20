import Patchelf.CLI.Flags
namespace Patchelf.Research.PrintedPath
open Patchelf.Elf Patchelf.CLI

def request : FlagArgs := { flags := ["--print-rpath"] }

private theorem io_pure_bind (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

/-- Reopening the emitted file uses the ordinary flag handler and its byte-preserving
stdout write. The returned IO result still reports a failed stdout write. -/
theorem line (file : System.FilePath) (src text : ByteArray) (w₀ w₁ : Void IO.RealWorld)
    (opened : IO.FS.readBinFile file w₀ = .ok src w₁)
    (path : ClassView.PrintPath.read src = .ok (some text)) :
    flagFile request {} file w₀ = flagLine text w₁ := by
  have self : (src == src) = true := by 
    cases src with
    | mk data => change (data == data) = true; simp
  have publish : publishFlagFile request {} file src src = pure () := by
    simp [publishFlagFile,request,FlagArgs.editsSearchPath,FlagArgs.bytesValue,FlagArgs.pathValue,
      FlagArgs.value,FlagArgs.has,io_pure_bind,bne,self]
  unfold flagFile
  change EST.bind (IO.FS.readBinFile file) _ w₀ = _
  simp only [EST.bind,opened]
  simp [printPathBytes,request,FlagArgs.has,path,IO.ofExcept,io_pure_bind] at *
  simp_all
  exact congrFun (io_bind_pure (flagLine text)) w₁
#print axioms line
end Patchelf.Research.PrintedPath
