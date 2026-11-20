import Patchelf.CLI.PathOccurrences
namespace Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView

theorem short_identity {src raw : ByteArray} {force : Bool}
    (short : pathNameSource src = .error "unterminated dynamic table")
    (original : memorySamePath src raw force = .ok ()) (ordinary : Except String ByteArray) :
    (evidence src raw force >>= fun e => e.choose src raw force ordinary) = .ok src := by
  simp [evidence, short, original, Evidence.choose, Except.isOk, Bind.bind, Except.bind]
  rfl

theorem cut_identity {src raw : ByteArray} {force : Bool} {roles : PathNameSource}
    (read : pathNameSource src = .ok (some roles))
    (cut : roles.worlds.any (fun (_,rs) => rs.any (fun r =>
      r.strings.any (fun (tag,text) => pathTag tag && text.isNone))) = true)
    (original : memorySamePath src raw force = .ok ()) (ordinary : Except String ByteArray) :
    (evidence src raw force >>= fun e => e.choose src raw force ordinary) = .ok src := by
  simp [evidence, read, cut, original, Evidence.choose, Except.isOk, Bind.bind, Except.bind]
  rfl
theorem memory_place (src raw : ByteArray) (force : Bool) (size : Option Nat)
    (writer : Option Nat → Except String ByteArray) :
    Evidence.place .memoryIdentity src raw force size writer = .ok src := rfl

theorem short_place {src raw : ByteArray} {force : Bool}
    (short : pathNameSource src = .error "unterminated dynamic table")
    (original : memorySamePath src raw force = .ok ()) (size : Option Nat)
    (writer : Option Nat → Except String ByteArray) :
    (evidence src raw force >>= fun e => e.place src raw force size writer) = .ok src := by
  simp [evidence, short, original, Except.isOk, Bind.bind, Except.bind]
  rfl

theorem cut_place {src raw : ByteArray} {force : Bool} {roles : PathNameSource}
    (read : pathNameSource src = .ok (some roles))
    (cut : roles.worlds.any (fun (_,rs) => rs.any (fun r =>
      r.strings.any (fun (tag,text) => pathTag tag && text.isNone))) = true)
    (original : memorySamePath src raw force = .ok ()) (size : Option Nat)
    (writer : Option Nat → Except String ByteArray) :
    (evidence src raw force >>= fun e => e.place src raw force size writer) = .ok src := by
  simp [evidence, read, cut, original, Except.isOk, Bind.bind, Except.bind]
  rfl
end Patchelf.CLI.PathOccurrences
