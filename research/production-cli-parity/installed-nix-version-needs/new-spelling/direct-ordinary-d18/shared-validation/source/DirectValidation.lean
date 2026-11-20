import DirectPlanImage
import SourceValidation
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
open DirectFitting Patchelf.Research.FittingSlot
namespace DirectParser

theorem Coordinates.validated (q : SlotPlan opts src text e) (c : Coordinates q i ix n)
    (source : SourceSize e i q.tv.dynstr.size) (old : e.dynstr=some q.tv.dynstr.toTable)
    (original : OriginalValidation e) (first : q.tv.dynstr.bytes[0]?=some 0) (pos : 0 < ix) :
    ∃ pe, parse (emit src [(q.slot.span,q.slot.bytes)]) = .ok pe ∧
      pe.elf = modeled e i q.tv.dynstr.bytes text ix n ∧
      validateElfFile pe.elf = .ok () := by
  have extent : q.tv.dynstr.bytes.size = q.area.len := by
    rw [←c.pool]
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left c.backed]
    omega
  have bounded : ix+n < q.tv.dynstr.bytes.size := extent ▸ c.inside
  have fit : text.size ≤ ix+n-ix := by have := q.fits; have := c.stop; omega
  have ord := Nat.le_add_right ix n
  let pool : StringTable := ⟨rewritePathRange q.tv.dynstr.bytes ix (ix+n) text⟩
  have sz : pool.bytes.size = q.tv.dynstr.size := Patchelf.Research.VerdefPath.rewrite_size _ _ _ _ ord bounded fit
  have frame : SourceSize e i pool.bytes.size := sz.symm ▸ source
  have abi : pool.AbiWellFormed := by
    refine ⟨pool_wf _ _ _ _ ord bounded fit,Or.inr ?_⟩
    exact (Patchelf.Research.VerdefPath.rewrite_outside _ _ _ _ 0 ord bounded fit (.inl pos)).trans first
  have good := frame.valid old sz.symm abi original.valid
  have out := c.image q
  let pe : ParsedElf := ⟨_,good⟩
  refine ⟨pe,?_,rfl,frame.validator old sz.symm abi original⟩
  unfold parse
  rw [out]
  change (if h : (putPool e i pool).IsValid then _ else _) = _
  rw [dif_pos good]
  rfl

def checkOriginal (q : SlotPlan opts src text e) (header : Parse.parseHeader src = .ok e.header)
    (parsed : parseImage src = .ok e) : Option (PLift (∃ pe,
      parse (emit src [(q.slot.span,q.slot.bytes)]) = .ok pe ∧ validateElfFile pe.elf = .ok ())) := do
  let ⟨i,selected⟩ ← pick e.dynstrIdx
  let ix := q.row.value.toNat
  let n := q.slot.stop
  let ⟨c⟩ ← coordinates? q i ix n header parsed
  let ⟨k⟩ ← fact (i < e.sections.size)
  let s := e.sections[i]'k
  let ⟨ty⟩ ← fact (s.type = Layout.ShType.SHT_STRTAB)
  let ⟨len⟩ ← fact (s.encodedSize = q.tv.dynstr.size)
  let ⟨shstr⟩ ← fact (i ≠ e.header.shstrndx.toNat)
  let ⟨interp⟩ ← fact (e.interpIdx ≠ some i)
  let ⟨old⟩ ← fact (e.dynstr = some q.tv.dynstr.toTable)
  let ⟨v⟩ ← originalValidation e
  let ⟨initial⟩ ← fact (q.tv.dynstr.bytes[0]? = some 0)
  let ⟨pos⟩ ← fact (0<ix)
  let owner : PoolOwner e i := ⟨fun _ => ty,selected,shstr,by intro j hj eq; subst eq; exact interp hj⟩
  let support : SourceSize e i q.tv.dynstr.size := ⟨owner,k,len⟩
  return ⟨(c.validated q support old v initial pos).imp fun _ h => ⟨h.1,h.2.2⟩⟩
end DirectParser
#print axioms DirectParser.Coordinates.validated
