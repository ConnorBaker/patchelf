import Issued
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth
theorem makeRoom_original (v : View) (src staged : ByteArray) (area : Span) (page : Nat) (p : Nat → Prop)
    (size : staged.size=src.size) (resources : FitsGeometry v src area page p) :
    ∃ patched, makeRoom v src staged area page=.ok (advance v src area page,patched) ∧ Keeps patched staged p := by
  apply room_source v src area page p resources v.format.put (fun b => Keeps b staged p) staged ⟨rfl,fun _ _ => rfl⟩
  intro s base k value acc kept fit apart
  have eq := kept.1.trans size
  obtain ⟨out,wrote,same,frame⟩ := ClassWrites.scalarFrame v.format acc s base k value (eq ▸ fit)
  exact ⟨out,wrote,same.trans kept.1,fun i h => (frame i (apart i h)).trans (kept.2 i h)⟩
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.makeRoom_original
