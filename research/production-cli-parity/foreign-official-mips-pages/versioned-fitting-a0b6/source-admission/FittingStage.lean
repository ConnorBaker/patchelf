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

private theorem counted {out req : ByteArray} {pos : Nat}
    (stored : out.extract pos (pos+req.size+1) = req.push 0) :
    requestedCString out pos req = .ok (visible req) := by
  have self : (req.push 0 == req.push 0) = true := beq_self_eq_true (req.push 0).data
  cases h : StringTable.findNullFrom req 0 0 <;> simp [requestedCString,visible,h,stored,self,need,bind,Except.bind,pure,Except.pure]

/-- Select the window exactly as replaceSlot does. Compare the finite predictions
    with the public command only after acquiring the source certificate. -/
def acquire (src req : ByteArray) : Except String (Fit src req) := do
  let ⟨v,h⟩ ← marked (view src)
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let rows ← v.format.rows src dyn.file
  let i ← replacementRow rows ⟨pool.file.bytes src⟩ none req
  let field := v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size)
  let ix := field .value
  need (field .tag == 15 && (← v.backing src pool.addr pool.file.len) == pool.file) "source path tag or nominal owner"
  let some name := (StringTable.mk (pool.file.bytes src)).lookup ix | throw "original spelling"
  let n := name.size
  let s : Span := ⟨pool.file.pos+ix,n+1⟩
  let reads := (← mipsFitReads v src dyn pool s).filter (fun (r : Span) => r.overlaps s)
  let ws := W src pool.file ix n req
  let ⟨valid⟩ ← demand (Licensed src ws reads) "retained source conflict"
  let ⟨area,result⟩ ← readRoles src req v h ix n
  let ⟨owner⟩ ← demand (area = pool.file) "selected section differs"
  let patch := rewritePathRange (s.bytes src) 0 n req
  let ⟨stored⟩ ← demand (req.size = n ∧ patch = req.push 0) "counted assignment"
  have written : s.bytes (emit src ws) = patch := emit_word valid (by simp [ws,W,s,patch])
  have c : requestedCString (emit src ws) s.pos req = .ok (visible req) := by
    have spelling : (emit src ws).extract s.pos (s.pos + req.size + 1) = req.push 0 := by
      simpa only [Span.bytes,s,Nat.add_assoc,stored.1] using written.trans stored.2
    exact counted spelling
  have fresh : (do let u ← view (emit src ws); u.stringRoles (emit src ws)) = .ok (requested req result.val) := by
    exact (congrArg (fun g => (do let u ← view (emit src (W src g ix n req)); u.stringRoles (emit src (W src g ix n req)))) owner).symm.trans result.property.2
  have prior : (do let u ← view src; u.stringRoles src) = .ok result.val := by
    rw [h]
    exact result.property.1
  return ⟨s,patch,reads,result.val,DynamicRows.write_useful valid,fun _ hr => emit_read valid hr,prior,c,fresh⟩

end MipsStationary
#print axioms MipsStationary.acquire
