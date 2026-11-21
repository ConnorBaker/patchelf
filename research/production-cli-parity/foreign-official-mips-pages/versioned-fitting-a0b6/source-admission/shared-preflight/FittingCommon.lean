import FittingRoles
open Patchelf.Elf ClassView StoredNeeded MipsStationary Patchelf.Research.Soname

namespace MipsStationary
structure Fit (src req : ByteArray) where
  slot : Span
  patch : ByteArray
  reads : List Span
  old : List Refs
  write : DynamicRows.write src [(slot,patch)] reads = .ok (emit src [(slot,patch)])
  retained : ∀ r ∈ reads, r.bytes (emit src [(slot,patch)]) = r.bytes src
  original : (do let v ← view src; v.stringRoles src) = .ok old
  text : requestedCString (emit src [(slot,patch)]) slot.pos req = .ok (visible req)
  roles : (do let v ← view (emit src [(slot,patch)]); v.stringRoles (emit src [(slot,patch)])) = .ok (requested req old)

theorem counted {out req : ByteArray} {pos : Nat}
    (stored : out.extract pos (pos+req.size+1) = req.push 0) :
    requestedCString out pos req = .ok (visible req) := by
  have self : (req.push 0 == req.push 0) = true := beq_self_eq_true (req.push 0).data
  cases h : StringTable.findNullFrom req 0 0 <;> simp [requestedCString,visible,h,stored,self,need,bind,Except.bind,pure,Except.pure]


end MipsStationary
