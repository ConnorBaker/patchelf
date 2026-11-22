import Patchelf.CLI.Flags

open Patchelf.Elf
namespace Patchelf.CLI

/-- A no-op preserves the complete incoming state, including any old moved field. -/
example (a : FlagArgs) (opts : Options) (frame : Option (List ClassView.Span))
    (transport : Option ReplacementTransport) (s : FlagFileState) (h : a.replacements = []) :
    (flagReplacement a opts frame transport).run s = pure ((),s) := by
  simp [flagReplacement, h]

end Patchelf.CLI
