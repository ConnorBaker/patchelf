import NoteCollection
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRemoval
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
/-- The source prefix is decoded on the original file. Agreement with the
original retained observation is a sufficient NOTE-topology profile, independent
of future target interpretation. Planned row and page resources remain explicit. -/
def retainedNoteResources (src : ByteArray) (ws : Words) (v : View) :
    Except String (PLift (retainedNotes (emit src ws)=retainedNotes src)) := do
  let m := model src ws v.format
  let ⟨g⟩ ← m.enroll
  let ⟨areas,areaRead,_⟩ ← noteResources src ws v
  let ⟨payloadLicence⟩ ← demand (Licensed src ws (areas.map (·.area)))
    "retained NOTE payload conflicts with assignments"
  let ⟨observed,sourceRead⟩ ← marked (collectNotes v.format src areas
    (Array.replicate m.v.segments.size none))
  let ⟨original,oldRead⟩ ← marked (retainedNotes src)
  let ⟨equal⟩ ← demand ((original==noteProjection observed)=true)
    "planned surviving NOTE topology changes original meanings"
  return ⟨by
    have same : original=noteProjection observed := by simpa only [beq_iff_eq] using equal
    have reading : collectNotes m.v.format m.out areas
        (Array.replicate m.v.segments.size none)=.ok observed := by
      rw [fixed_out]
      exact (collectNotes_frame areas (fun a ha => emit_read payloadLicence (List.mem_map.mpr ⟨a,ha,rfl⟩)) _).trans sourceRead
    have fields := m.program g
    have runtime := (runtimeAreas_congr m.v src.size _ m.ph fields).trans areaRead
    have length : m.out.size=src.size := by rw [fixed_out]; exact emit_size
    have final := retainedNotes_collect (m.parsed g) (by rw [length]; exact runtime) reading
    rw [show m.out=emit src ws from fixed_out,←same,←oldRead] at final
    exact final⟩
end CacheRemoval
#print axioms CacheRemoval.retainedNoteResources
