import UniformNotes
import PreparedOwner
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.Encoder
namespace Patchelf.Research.UniformNotes
open FreshPath MappedWire

def geometry (v : View) (size : Nat) (p : Row) (areas : List RuntimeNoteArea) :
    Except String (Geometry v size p areas) := do
  let ⟨ws,worlds⟩ ← marked (phtWorlds v p .both)
  let ⟨canon⟩ ← demand (∀ w ∈ ws, ∀ o ∈ w.2.2, o = v.pht.pos) "alternate program table"
  let ⟨bound⟩ ← demand ((Span.mk v.pht.pos v.pht.len).within size = true) "program table bounds"
  let ⟨agrees⟩ ← demand (∀ w ∈ ws, (noteAreasIn v size p [w.2.1]).toOption = some areas) "ordered NOTE geometry differs"
  return ⟨ws,worlds,canon,bound,by
    intro w hw
    have hit := agrees w hw
    cases h : noteAreasIn v size p [w.2.1] <;> simp_all [Except.toOption]⟩

private theorem adapt (g : Geometry v size p areas)
    (same : ∀ i ∈ List.range v.segments.size, r i = p i) :
    ∃ h : Geometry v size r areas, h.worlds = g.worlds :=
  ⟨⟨g.worlds,(NoteSelectors.worlds_eq v r p .both same).trans g.elected,g.canonical,g.bound,
     fun w hw => (NoteSelectors.areas_eq v size r p _ same).trans (g.areasAt w hw)⟩,rfl⟩

private theorem sameRows (xs : List RuntimeNoteArea) (h : ∀ a ∈ xs, a.area.bytes dst = a.area.bytes src) :
    xs.mapM (fun a => a.meanings f dst) = xs.mapM (fun a => a.meanings f src) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,ih (fun a ha => h a (by simp [ha]))]
    simp only [RuntimeNoteArea.meanings,h a (by simp)]

structure Transfer (src : ByteArray) (t : ElfFile) (p : PlacedHeader t) where
  areas : List RuntimeNoteArea
  planned : Geometry p.v (encodedFileSize t) (ph p.v (phtWire t)) areas
  available : ∀ a ∈ areas, (contentAt t a.area).isOk = true
  value : RoleNotes
  before : roleNotes src = .ok value
  after : roleNotes (encodeBody t) = .ok value

def transfer (src : ByteArray) (t : ElfFile) (p : PlacedHeader t) : Except String (Transfer src t p) := do
  let ⟨v,seen⟩ ← marked (view src)
  let ⟨fmt⟩ ← demand (p.v.format = v.format) "NOTE format changed"
  let r := raw v src v.pht.pos
  let ws ← phtWorlds v r .both
  let some first := ws.head? | throw "no original loader worlds"
  let areas ← noteAreasIn v src.size r [first.2.1]
  let before ← geometry v src.size r areas
  let proposed ← geometry p.v (encodedFileSize t) (ph p.v (phtWire t)) areas
  let ⟨layout⟩ ← demand (sig proposed.worlds = sig before.worlds) "page or number of elected origins changed"
  let ⟨frames⟩ ← preserved src t areas
  let ⟨rs,reading⟩ ← marked (areas.mapM (·.meanings v.format src))
  have placed := adapt (r := raw p.v (encodeBody t) p.v.pht.pos) proposed (fun i hi => p.rows i (List.mem_range.mp hi))
  have finalRead : roleNotes (encodeBody t) = .ok (groups (sig before.worlds) (rs.filter (!·.isEmpty))) := by
    obtain ⟨physical,worlds⟩ := placed
    let physical' : Geometry p.v (encodeBody t).size (raw p.v (encodeBody t) p.v.pht.pos) areas :=
      ⟨physical.worlds,physical.elected,physical.canonical,by rw [encodeBody_size_eq]; exact physical.bound,
        by rw [encodeBody_size_eq]; exact physical.areasAt⟩
    rw [← layout,← worlds]
    apply role_read p.seen physical'
    rw [fmt,sameRows areas (fun a ha => by
      obtain ⟨piece,_,eq⟩ := frames a ha
      exact piece.property.trans eq),reading]
  return ⟨areas,proposed,fun a ha => by obtain ⟨b,h,_⟩ := frames a ha; rw [h]; rfl,_,role_read seen before reading,finalRead⟩
end Patchelf.Research.UniformNotes
#print axioms Patchelf.Research.UniformNotes.transfer
