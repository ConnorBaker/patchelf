import OriginalChecked
import CleanValidity
open Patchelf Elf ClassView MappedPathSet PoolSource
namespace Moved.Requested

def succeed (src raw : ByteArray) : E {r : Result src raw // ∃ pe, parse src=.ok pe ∧
    CLI.moveOrdinaryPool src pe.elf raw=.ok r.move.clean} := do
  let r ← fromOriginal src raw
  let ⟨cert⟩ ← CleanValidity.closed r.move
  return ⟨r,by obtain ⟨pe,old,entry⟩ := r.command; exact ⟨pe,old,entry.trans cert⟩⟩
end Moved.Requested
