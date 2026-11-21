import LiteralArgs
open Patchelf Elf CLI
namespace ModeCommand.Literal

def opts (dest : String) (force debug : Bool) : Options := {options dest force with debug}

theorem arguments_file (src text : ByteArray) (dest file : String) (force debug : Bool)
    (w u : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src u)
    (foreign : src[4]?=some 1) (set : ClassView.setClassPath src text force none 4096 false=.ok out) :
    flagFile (args text dest file force) (opts dest force debug) ⟨file⟩ w =
      flagFile (request text dest force) (options dest force) ⟨file⟩ w := by
  exact (flag_reachedAt text dest force ⟨file⟩ src out w u read foreign set #[file] debug).trans
    (flag_reached text dest force ⟨file⟩ src out w u read foreign set).symm
end ModeCommand.Literal
