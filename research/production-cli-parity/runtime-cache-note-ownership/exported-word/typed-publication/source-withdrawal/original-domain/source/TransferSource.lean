import TransportNotes
import OwnerReady
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.Encoder
namespace Patchelf.Research.UniformNotes
open FreshPath MappedWire

private theorem demanded {p : Prop} [Decidable p] (h : p) (msg : String) :
    demand p msg = .ok ⟨h⟩ := by simp [demand,h]

private theorem mark {r : Except String α} (h : r = .ok a) : marked r = .ok ⟨a,h⟩ := by cases h; rfl
private theorem geometry_ok (g : Geometry v size p areas) : geometry v size p areas = .ok g := by
  obtain ⟨ws,elected,canon,bound,area⟩ := g
  have equal : ∀ w ∈ ws, (noteAreasIn v size p [w.2.1]).toOption = some areas := by
    intro w hw; rw [area w hw]; rfl
  simp only [geometry,mark elected,demanded canon,demanded bound,demanded equal,bind,Except.bind,pure,Except.pure]

structure Source (src : ByteArray) (t : ElfFile) (target : View) where
  v : View
  input : view src = .ok v
  format : target.format = v.format
  areas : List RuntimeNoteArea
  before : Geometry v src.size (raw v src v.pht.pos) areas
  first : World
  start : before.worlds.head? = some first
  planned : Geometry target (encodedFileSize t) (ph target (phtWire t)) areas
  layout : sig planned.worlds = sig before.worlds
  windows : ∀ a ∈ areas, ∃ i, PayloadBacking src t a.area i
  decode : ∃ rows, areas.mapM (·.meanings v.format src) = .ok rows

theorem transfer_from (p : PlacedHeader t) (s : Source src t p.v) : ∃ tr, transfer src t p = .ok tr := by
  have area := s.before.areasAt s.first (List.mem_of_head? s.start)
  obtain ⟨rs,rsok⟩ := s.decode
  obtain ⟨⟨frames⟩,m⟩ := preserved_ready (fun a ha => (s.windows a ha).elim fun _ h => h.read)
  simp only [transfer,mark s.input,demand,s.format,↓reduceDIte,bind,Except.bind,s.before.elected,
    s.start,area,geometry_ok s.before,geometry_ok s.planned,s.layout,m,mark rsok,pure,Except.pure]
  exact ⟨_,rfl⟩
end Patchelf.Research.UniformNotes
#print axioms Patchelf.Research.UniformNotes.transfer_from
