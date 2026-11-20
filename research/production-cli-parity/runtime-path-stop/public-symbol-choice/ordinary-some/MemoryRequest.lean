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
end Patchelf.CLI.PathOccurrences
