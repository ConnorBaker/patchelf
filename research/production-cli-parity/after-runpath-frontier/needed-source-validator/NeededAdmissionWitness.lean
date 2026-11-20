import NeededAdmission
namespace Patchelf.Research.NeededValidation
open Elf ClassView StoredNeeded

/-- Construct the qualification exclusively from the source bytes and proposed sparse words. -/
def qualify (src : ByteArray) (ws : Words) : Except String {h // Ready src ws h} := do
  match hp : Parse.parseHeader src with
  | .error _ => throw "source header"
  | .ok h =>
    match hv : validateElfFile (file src h) with
    | .error _ => throw "source validation"
    | .ok () =>
      if hl : Licensed src ws (metadataSpans h) then
        if hs : ∀ sh ∈ (Decode.decodeShdrs src h.shoff.val h.shnum.toNat).toList,
          sectionRoom src ws (poolLimit (file src h)) sh then
          return ⟨h,hp,hv,hl,hs⟩
        else throw "source section or DYNAMIC resource"
      else throw "source table resource"

def witness (src : ByteArray) (opts : List Names) : Except String
    {ws : Words // ∃ pe, parse (emit src ws) = .ok pe ∧ validateElfFile pe.elf = .ok ()} := do
  let (((f,sites),_),_) ← (requirements src.size).run src
  let plan ← assign src opts f sites
  let ws := writes sites plan.val
  let q ← qualify src ws
  return ⟨ws,admitted q.property⟩

end Patchelf.Research.NeededValidation
