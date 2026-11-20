import RoleCommonPublish
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.Encoder
namespace Patchelf.Research.RoleCommonSource
open UniformNotes FreshPath MappedWire WatchedPublication

private theorem demanded {p : Prop} [Decidable p] (h : p) (msg : String) :
    demand p msg = .ok ⟨h⟩ := by simp [demand,h]

private theorem mark {r : Except String α} (h : r = .ok a) : marked r = .ok ⟨a,h⟩ := by cases h; rfl

theorem geometry_of (g : Geometry v size p areas) : geometry v size p areas = .ok g := by
  obtain ⟨ws,elected,canon,bound,each⟩ := g
  have equal : ∀ w ∈ ws, (noteAreasIn v size p [w.2.1]).toOption = some areas := by
    intro w hw; rw [each w hw]; rfl
  simp only [geometry,mark elected,demanded canon,demanded bound,demanded equal,bind,Except.bind,pure,Except.pure]

theorem shape_of (s : Shape v size p) : shape v size p = .ok s := by
  obtain ⟨as,g,full,ord,first⟩ := s
  obtain ⟨w,ws,o,os,head,origin⟩ := first
  simp only [shape,mark full,geometry_of g,demanded ord,bind,Except.bind,pure,Except.pure]
  split
  · rename_i h; rw [head] at h; contradiction
  · split
    · rename_i h; simp_all; grind
    · rfl

theorem common_of
    (selected : withdraw src mode text q keys b = .ok r)
    (header : placedHeader r.2.2.2.path.placed = .ok h)
    (seen : view src = .ok v)
    (old : Shape v src.size (raw v src v.pht.pos))
    (planned : Shape h.v (encodedFileSize r.2.2.2.path.placed) (ph h.v (phtWire r.2.2.2.path.placed))) :
    ∃ x, roleCommon src mode text q keys b = .ok x ∧ x.1 = encodeBody r.2.2.2.path.placed := by
  unfold roleCommon checkFromRoles
  simp only [mark selected,header,mark seen,shape_of old,shape_of planned,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl,rfl⟩
#print axioms common_of
end Patchelf.Research.RoleCommonSource
