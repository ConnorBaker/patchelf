import SuccessfulMove
open Patchelf Elf ClassView MappedPathSet PoolSource
namespace Moved.Requested

/-- The ordinary caller tries the default placement first. Enter the second arm
only when the source forecast proves the first arm actually returned an error. -/
def choose (src raw : ByteArray) : E {r : Result src raw // ∃ pe, parse src=.ok pe ∧
    (CLI.moveOrdinaryPool src pe.elf raw <|> CLI.moveOrdinaryPool src pe.elf raw true)=.ok r.move.clean} := do
  match ← classify src raw false with
  | .accepted r policy =>
    let ⟨done⟩ ← r.finish
    return ⟨r,by
      obtain ⟨pe,parsed,entry⟩ := done
      rw [policy] at entry
      exact ⟨pe,parsed,by rw [entry]; rfl⟩⟩
  | .rejected _ prior =>
    let ⟨r,done⟩ ← succeed src raw true
    return ⟨r,by
      obtain ⟨pe,parsed,rejected⟩ := prior
      obtain ⟨pe',parsed',entry⟩ := done
      rw [parsed] at parsed'
      cases parsed'
      exact ⟨pe,parsed,by rw [rejected]; exact entry⟩⟩
end Moved.Requested
