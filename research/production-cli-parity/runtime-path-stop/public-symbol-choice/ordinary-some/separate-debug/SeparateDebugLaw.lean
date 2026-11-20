import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView
namespace Patchelf.CLI.PathOccurrences

theorem debug_place {src raw : ByteArray} {force : Bool} {msg : String}
    (read : pathNameSource src = .error msg) (debug : separateDebugPath src = .ok ())
    (size : Option Nat) (writer : Option Nat → Except String ByteArray) :
    (evidence src raw force >>= fun e => e.place src raw force size writer) = .ok src := by
  by_cases short : (msg == "unterminated dynamic table" && (memorySamePath src raw force).isOk) = true
  · simp [evidence, read, short, Bind.bind, Except.bind]
    rfl
  · simp [evidence, read, short, debug, Except.isOk, Bind.bind, Except.bind]
    rfl
end Patchelf.CLI.PathOccurrences
