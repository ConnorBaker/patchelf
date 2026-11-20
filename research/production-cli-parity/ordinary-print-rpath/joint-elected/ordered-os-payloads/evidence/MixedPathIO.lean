import Patchelf.CLI.Flags
namespace Patchelf.Research.PrintedPath
open Elf CLI

def mixedAction (printing remove : Bool) (text : ByteArray) (dest : String) : FlagArgs :=
  let flags := if printing then ["--print-rpath"] else []
  if remove then {flags := "--remove-rpath" :: flags, values := [("--output",.inl dest)]}
  else {flags := flags,values := [("--set-rpath",.inr text),("--output",.inl dest)]}

/-- With only a set or removal request, the native action interpreter prints
the bytes at entry and then executes the same mutation on the same state. -/
theorem mixed_native_actions (remove : Bool) (text : ByteArray) (dest : String)
    (opts : Options) (st : FlagFileState) :
    (flagRunActions (mixedAction true remove text dest) opts).run st =
      (do printPathBytes st.bytes
          (flagRunActions (mixedAction false remove text dest) opts).run st) := by
  have pureBind {α β : Type} (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
  have assoc {α β γ : Type} (x : IO α) (f : α → IO β) (g : β → IO γ) :
      (x >>= f) >>= g = x >>= (fun v => f v >>= g) := by
    funext w
    change EST.bind (EST.bind x f) g w = EST.bind x _ w
    cases h : x w <;> simp only [EST.bind,h] <;> rfl
  cases remove <;> simp [flagRunActions,mixedAction,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.value,
    FlagArgs.pathValue,FlagArgs.byteStrings,List.lookup,StateT.run_bind,StateT.run_pure,
    StateT.run_get,FlagArgs.strings,pureBind,assoc]

#print axioms mixed_native_actions
end Patchelf.Research.PrintedPath
