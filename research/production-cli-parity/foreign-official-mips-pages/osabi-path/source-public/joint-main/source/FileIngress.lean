import LiteralArgs
open Patchelf Elf CLI
namespace ModeCommand.Literal

def opts (dest : String) (force debug : Bool) : Options := {options dest force with debug}

end ModeCommand.Literal
