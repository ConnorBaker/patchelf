import Patchelf.CLI.Flags
open Patchelf Elf
namespace Patchelf.CLI.Compared
def previous (a : FlagArgs) (opts : Options) : FlagRun Unit := do
  if !a.replacements.isEmpty then
    let st ← get
    if let some request ← IO.ofExcept (NeededReplacement.request st.bytes st.parsed.elf a.replacements) then
      if request.invalidate then flagDropResolutionCache
      let current ← get
      let out ← IO.ofExcept (request.apply current.bytes current.parsed.elf opts.pageSize)
      flagStep (.ok (.bytes out)) .replaceNeeded
      let retained := (← get).bytes
      if retained != out then IO.ofExcept (request.check retained)
theorem replacement (a : FlagArgs) (opts : Options) : flagReplacement a opts none = previous a opts := by
  rfl
end Patchelf.CLI.Compared
