import ModeDispatch
import Patchelf.CLI.Flags
namespace ModeCommand
open Patchelf Elf CLI
def request (text : ByteArray) (dest : String) (force : Bool) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [],
   values := [("--set-rpath",.inr text),("--output",.inl dest)]}
def options (dest : String) (force : Bool) : Options :=
  {outputPath := some ⟨dest⟩,forceRpath := force}

end ModeCommand
