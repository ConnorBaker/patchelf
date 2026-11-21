import Patchelf.Elf.SourceInsertion.GeometrySource
open Patchelf Elf ClassView StoredNeeded I386Image Fields.Columns
namespace PrefixFamily

theorem granted (h : P) [Decidable P] (why : String) :
    demand P why=.ok ⟨h⟩ := by simp [demand,h]
theorem read_ok {r : Except String α} (h : r=.ok x) :
    getRead r=.ok ⟨x,h⟩ := by cases h; rfl

/-- Every field of the existing aggregate permission is consumed by the real admission. -/
theorem frame_enroll (p : Model) (f : p.Frame) : p.enroll=.ok ⟨f⟩ := by
  obtain ⟨⟨a,b,c⟩,d,e,k,h,⟨f1,f2,f3,f4,f5,f6,f7,f8,f9⟩,ph,sh,i,n⟩ := f
  unfold Model.enroll
  unfold Fields.Columns.Names at n
  simp (disch := first | assumption | rfl | exact ⟨a,b,c,d,e⟩ | exact ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9⟩) only
    [granted,read_ok k,bind,Except.bind,pure,Except.pure]

abbrev loadRows (p : Model) := (progRows p.v p.ph).filter fun r => r .kind==1
abbrev roots (p : Model) := phtOrigins p.v.pht (layers p.v p.ph)
  [some (mainPhtAddress p.v.pht (loadRows p)),
   glibcPhtAddress p.v.pht (progRows p.v p.ph) (layers p.v p.ph)]
structure Sites (p : Model) (ext : Span) : Prop where
  arch : p.h .machine=3 ∧ p.format.wide=false ∧ p.format.msb=false ∧
    ((p.datum 8)[7]?=some 0 ∨ (p.datum 8)[7]?=some 3)
  align : (loadRows p).all (fun r => r .address%4096==r .offset%4096)=true
  selected : roots p=.ok [p.v.pht.pos,p.v.pht.pos]
  extent : p.v.pht.pos+p.v.pht.len≤p.size
  dynamic : dynamic p.v p.ph=#[ext]

theorem geometry_at (p : Model) (f : p.Frame) (s : Sites p ext) :
    ∃ g, p.geometry f=.ok g ∧ g.pages=layers p.v p.ph ∧ g.origin=p.v.pht.pos ∧ g.ext=ext := by
  have fit : [p.v.pht.pos,p.v.pht.pos].all (fun i => decide (i+p.v.pht.len≤p.size))=true := by simp [s.extent]
  unfold Model.geometry
  simp only [granted s.arch,granted s.align,bind,Except.bind]
  have selected := s.selected
  unfold roots loadRows at selected
  split
  · rename_i why bad; rw [selected] at bad; contradiction
  · rename_i os he; have eq := Except.ok.inj (he.symm.trans selected); subst os
    simp only [granted (Eq.refl _),granted fit]
    have atZero : (dynamic p.v p.ph)[0]?=some ext := by rw [s.dynamic]; rfl
    split
    · rename_i x hx; have eq := Option.some.inj (hx.symm.trans atZero); subst x
      simp only [granted s.dynamic]
      exact ⟨_,rfl,rfl,rfl,rfl⟩
    · rename_i bad; simp_all

end PrefixFamily
#print axioms PrefixFamily.frame_enroll
#print axioms PrefixFamily.geometry_at
