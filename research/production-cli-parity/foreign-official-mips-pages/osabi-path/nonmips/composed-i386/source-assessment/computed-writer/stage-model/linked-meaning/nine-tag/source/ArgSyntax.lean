import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
namespace ClassLiteral
/-- The last argument is an input filename in the actual flag grammar. -/
structure Names (text dest file : String) : Prop where
  counted : text.contains '�' = false
  path : text.startsWith "@" = false
  output : dest.startsWith "@" = false
  destName : dest ≠ ""
  fileName : file ≠ ""
  help : file ≠ "--help"
  short : file ≠ "-h"
  version : file ≠ "--version"
  replacement : file ≠ "--replace-needed"
  switch : file ∉ switches
  operand : file ∉ operands

def options (dest : String) (force : Bool) : Options := { outputPath := some ⟨dest⟩, forceRpath := force }
def opts (dest : String) (force debug : Bool) : Options := {options dest force with debug}
end ClassLiteral
