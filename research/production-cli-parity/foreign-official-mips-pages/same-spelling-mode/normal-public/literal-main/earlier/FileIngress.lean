import LiteralArgs
open Patchelf Elf CLI
namespace ModeCommand.Literal

def opts (dest : String) (force debug : Bool) : Options := {options dest force with debug}

private theorem iop (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl
private theorem iop2 (x : IO α) : (x >>= pure) = x := by
  funext w; change EST.bind x _ w=x w; cases h : x w <;> simp [EST.bind,h] <;> rfl
private theorem ep (x : α) : (pure x : Except String α)=.ok x := rfl
private theorem eb (x : α) (f : α → Except String β) : (Except.ok x >>= f)=f x := rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 700000 in
theorem arguments_file (src text : ByteArray) (dest file : String) (force debug : Bool)
    (w u : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src u)
    (foreign : src[4]?=some 1) (set : ClassView.setClassPath src text force none 4096 false=.ok out) :
    flagFile (args text dest file force) (opts dest force debug) ⟨file⟩ w =
      flagFile (request text dest force) (options dest force) ⟨file⟩ w := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = EST.bind (IO.FS.readBinFile ⟨file⟩) _ w
  simp only [EST.bind,read]
  cases force <;> simp [args,opts,request,options,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.pathValue,
    FlagArgs.byteStrings,FlagArgs.value,List.lookup,foreign,set,iop,iop2,ep,eb,foreignPathFlags,replaceForeignNeeded,classDynamicFlags] <;> rfl
end ModeCommand.Literal
