import NameResources
open Patchelf Elf ClassView StoredNeeded I386Image Fields.Columns
namespace CacheRemoval
/-- Original source frames, original name and NOTE payloads, and explicitly
checked planned scalar/mapping resources derive the actual emitted query.
The runtime cache checker is a conclusion, never a qualification premise. -/
def cacheFree (src : ByteArray) (ws : Words) (v : View) :
    Except String (PLift (∃ ss,(noRuntimeCache src.size).run (emit src ws)=.ok ((),ss))) := do
  let m := model src ws v.format
  let ⟨g⟩ ← m.enroll
  let ⟨ns,picked,kind,noName⟩ ← nameResources src ws v
  let ⟨areas,areaRead,clean⟩ ← noteResources src ws v
  return ⟨by
    obtain ⟨ph,sh,ss,tables,pp,_⟩ := directory m g
    have count : m.v.segments.size=m.h .phnum := by simp [Model.v,metadata,tabulate]
    have fields : ∀ i<m.v.segments.size,ph i=m.ph i := fun i hi => pp i (count ▸ hi)
    have noteRead : runtimeNoteAreas m.v src.size ph=.ok areas :=
      (runtimeAreas_congr m.v src.size ph m.ph fields).trans areaRead
    have poolNames : (m.v.sections.any fun sec => (StringTable.mk (ns.file.bytes m.out)).lookup sec.name ==
        some ".note.nixos.ldcache".toUTF8)=false := by rw [fixed_out]; exact noName
    have nt : ∀ a∈areas,cacheNotesIn m.v.format a (a.area.bytes m.out)=.ok [] := by
      intro a ha; rw [fixed_out]; exact clean a ha
    have success := CacheRightsB61.success (m.v,ph,sh) m.out src.size tables picked kind poolNames noteRead nt
    exact ⟨_,by rw [←fixed_out (src:=src) (ws:=ws) (f:=v.format)]; exact success⟩⟩
/-- Ordinary callers acquire the format/owner view from these same original
bytes; no externally supplied interpretation is needed. -/
def originalCacheFreeResources (src : ByteArray) (ws : Words) :
    Except String (PLift (∃ ss,(noRuntimeCache src.size).run (emit src ws)=.ok ((),ss))) := do
  let v ← view src
  cacheFree src ws v
end CacheRemoval
#print axioms CacheRemoval.cacheFree

#print axioms CacheRemoval.originalCacheFreeResources
