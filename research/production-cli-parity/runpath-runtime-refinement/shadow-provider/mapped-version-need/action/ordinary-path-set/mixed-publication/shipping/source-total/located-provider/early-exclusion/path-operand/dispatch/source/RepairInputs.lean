import ProjectChangedFile
import PrioritySelection
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace EarlierSource

structure Slices (v : View) (b : ByteArray) (ls : List LoadPages) (o : Nat) (r : Role) : Prop where
  origin : r.origin = o
  requirements : atRole v b ls o = .ok r.requirements
  definitions : MappedDefinitions.atRole v b ls o = .ok r.definitions
  versions : MappedVersym.atRole v b ls o = .ok r.symbols.table?

theorem slices (h : readRole v b ls o = .ok r) : Slices v b ls o r := by
  unfold readRole at h
  obtain ⟨⟨d,rs⟩,dyn,h⟩ := getBind h
  obtain ⟨⟨addr,pool⟩,p,h⟩ := getBind h
  obtain ⟨refs,_,h⟩ := getBind h
  obtain ⟨req,hr,h⟩ := getBind h
  obtain ⟨sym,hs,h⟩ := getBind h
  obtain ⟨defs,hd,h⟩ := getBind h
  cases h
  constructor <;> simp [atRole,MappedDefinitions.atRole,MappedVersym.atRole,View.mappedStringTable,dyn,p,hr,hd,hs,
    bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

structure AtTwo (b : ByteArray) (s : Source) (p q : Nat) (r t : Role) : Prop where
  header : view b = .ok s.view
  pages : s.view.i386Pages b = some s.layers
  origins : s.view.i386ProgramRoles b s.layers = .ok [p,q]
  first : Slices s.view b s.layers p r
  second : Slices s.view b s.layers q t
  objects : (do objectValues s.view b s.layers (← objectLocations s.view b)) = .ok s.objectData

theorem ofTwo (e : elect b = .ok (some s)) (roles : s.roles = [r,t]) :
    ∃ p q, AtTwo b s p q r t := by
  unfold elect at e
  obtain ⟨v,h,e⟩ := getBind e
  split at e
  next layers pages =>
    obtain ⟨loc,hlo,e⟩ := getBind e
    obtain ⟨linked,_,e⟩ := getBind e
    obtain ⟨orig,ho,e⟩ := getBind e
    obtain ⟨parts,hparts,e⟩ := getBind e
    obtain ⟨data,hd,e⟩ := getBind e
    cases e
    change parts = [r,t] at roles
    subst parts
    cases orig with
    | nil => cases hparts
    | cons p os =>
      rw [List.mapM_cons] at hparts
      obtain ⟨pr,prh,hparts⟩ := getBind hparts
      obtain ⟨rest,resth,hparts⟩ := getBind hparts
      cases hparts
      cases os with
      | nil => cases resth
      | cons q tail =>
        rw [List.mapM_cons] at resth
        obtain ⟨qr,qrh,resth⟩ := getBind resth
        obtain ⟨fin,fh,resth⟩ := getBind resth
        cases resth
        cases tail with
        | nil =>
          exact ⟨p,q,⟨h,pages,ho,slices prh,slices qrh,by simp [hlo,hd,bind,Except.bind]⟩⟩
        | cons x xs =>
          rw [List.mapM_cons] at fh
          obtain ⟨_,_,fh⟩ := getBind fh
          obtain ⟨_,_,fh⟩ := getBind fh
          cases fh
  next => cases e
end EarlierSource
