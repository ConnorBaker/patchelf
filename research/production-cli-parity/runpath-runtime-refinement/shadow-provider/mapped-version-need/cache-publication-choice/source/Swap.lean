import ForeignMain

namespace Patchelf.Research.NeededPublic
open Elf StoredNeeded

/-- The executable's two processed replacements are in reverse option order on these distinct keys. -/
def swap := replacements "libchoice.so".toUTF8 "other.so".toUTF8 "other.so".toUTF8 "libchoice.so".toUTF8

structure Spelling : Prop where
  first : "libchoice.so".contains '�' = false
  second : "other.so".contains '�' = false
  dest : "published.elf".startsWith "@" = false

def spelling : Except String (PLift Spelling) := do
  if h : "libchoice.so".contains '�' = false ∧ "other.so".contains '�' = false ∧ "published.elf".startsWith "@" = false then
    return ⟨⟨h.1,h.2.1,h.2.2⟩⟩
  throw "literal command spelling"

theorem literal_swap_output (sp : Spelling) (src raw dst : ByteArray)
    (w : Void IO.RealWorld) (reached : Reached src w)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (run : NeededReplacement.foreignReplaceWithSpelling src swap 4096 = .ok raw)
    (chosen : CLI.cachePublication src raw (CLI.replacementAlternative
        (args "libchoice.so".toUTF8 "other.so".toUTF8 "other.so".toUTF8 "libchoice.so".toUTF8 "published.elf") src) = .ok dst)
    (keep : NeededReplacement.retainForeignOperands src dst = .ok ()) :
    main ["--replace-needed","libchoice.so","other.so","--replace-needed","other.so","libchoice.so",
      "--output","published.elf","input.elf"] w = command "published.elf" dst w := by
  apply foreign_output_at _ _ _ _ _ "libchoice.so".toUTF8 "other.so".toUTF8 "other.so".toUTF8 "libchoice.so".toUTF8 src raw dst w w w w w
  · simp [CLI.operandBytes,sp.first]; rfl
  · simp [CLI.operandBytes,sp.second]; rfl
  · simp [CLI.operandBytes,sp.second]; rfl
  · simp [CLI.operandBytes,sp.first]; rfl
  · exact sp.dest
  · decide
  · exact reached
  · exact foreign
  · exact run
  · exact chosen
  · exact keep
end Patchelf.Research.NeededPublic
#print axioms Patchelf.Research.NeededPublic.literal_swap_output
