import HeaderResource
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck.CompactPermit

theorem byteLicense (src : ByteArray) (code : UInt8) (s : Span) (fit : 7<src.size)
    (bounds : s.pos+s.len≤src.size)
    (safe : code=src[7] ∨ s.overlaps ⟨7,1⟩=false) :
    Licensed src (words code) [s] := by
  simp only [words,Licensed,List.mem_singleton,forall_eq] 
  change (_ ∧ _ ∧ ∀ i : Fin 1, _) ∧ (_ ∧ ∀ i : Fin 1, _)
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  refine ⟨⟨by omega,rfl,rfl⟩,bounds,?_⟩
  change s.pos≤7 → 7<s.pos+s.len → src[7]?=some code
  intro lo hi
  rcases safe with eq|outside
  · simp [getElem?_pos src 7 fit,eq]
  · have hits : s.overlaps ⟨7,1⟩=true := by
      simp [Span.overlaps,show s.len≠0 by omega,show s.pos<7+1 by omega,hi]
    simp [hits] at outside

abbrev Admission (src : ByteArray) (code : UInt8) := {r : ModeVirtual.HeaderSource src [] //
  code=src[7]! ∨ (!r.model.pht.overlaps ⟨7,1⟩ && !r.model.sht.overlaps ⟨7,1⟩ && r.model.exclusive ⟨7,1⟩)=true}

def acquire (src : ByteArray) (code : UInt8) : Except String (Admission src code) := do
  let r ← ModeVirtual.header src []
  if ok : code=src[7]! ∨ (!r.model.pht.overlaps ⟨7,1⟩ && !r.model.sht.overlaps ⟨7,1⟩ && r.model.exclusive ⟨7,1⟩)=true then return ⟨r,ok⟩
  throw "OSABI overlaps original physical metadata"

def Admission.certified (request : Admission src code) :
    {c : Resource src code // setClassOsAbi c.v src code=.ok (src.set! 7 code)} := Id.run do
  let r := request.val
  have fit : 7<src.size := by
    have n : 7<r.f.header.size := by cases h : r.f.wide <;> simp [Format.header,h,Schema.size,Format.word]
    exact Nat.lt_of_lt_of_le n r.fits.sizeFit
  have good : code=src[7] ∨ _ := request.property.imp_left fun e => e.trans (getElem!_pos src 7 fit)
  have q : code=src[7] ∨ ((r.model.pht.overlaps ⟨7,1⟩=false ∧ r.model.sht.overlaps ⟨7,1⟩=false) ∧ r.model.exclusive ⟨7,1⟩=true) := by
    simpa only [Bool.and_eq_true,Bool.not_eq_true'] using good
  let c : Resource src code := ⟨r,fit,byteLicense src code _ fit (by simp;omega) (.inr rfl),
    byteLicense src code _ fit r.fits.pht (q.imp_right (·.1.1)),
    byteLicense src code _ fit r.fits.sht (q.imp_right (·.1.2))⟩
  return ⟨c,by
    by_cases eq : code=src[7]
    · simp only [setClassOsAbi,getElem!_pos src 7 fit,eq,beq_self_eq_true,ite_true]
      congr 1
      cases src with | mk a =>
        change 7<a.size at fit
        change ByteArray.mk a=ByteArray.mk (a.set! 7 a[7])
        simp [Array.set!,Array.setIfInBounds,fit]
    · simp [c,Resource.v,setClassOsAbi,getElem!_pos src 7 fit,eq,q.resolve_left eq,need]
      rfl⟩
def resource (src : ByteArray) (code : UInt8) := (acquire src code).map Admission.certified
end OsAbiCheck.CompactPermit
#print axioms OsAbiCheck.CompactPermit.resource
