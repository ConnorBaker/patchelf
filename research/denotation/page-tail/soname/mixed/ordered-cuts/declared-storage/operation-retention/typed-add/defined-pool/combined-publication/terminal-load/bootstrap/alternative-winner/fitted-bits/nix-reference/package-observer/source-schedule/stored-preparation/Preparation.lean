import OriginalResources
import Visible
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI SourceWindow VersionSupport
namespace StoredPreflight

/-- Only these selector projections of the independently elected dynamic roles are used
    by the object/version checks on this source family. -/
def roleKey (r : PathNameRole) := (objectKey r,(r.rows.filter (·.1 == 0x6ffffffe)).isEmpty && r.uses.isEmpty)
def roster (s : PathNameSource) := s.worlds.map fun (page,rs) => (page,rs.map roleKey)

structure SameSelectors (s t : PathNameSource) : Prop where
  view : t.view = s.view
  linked : t.linked.map (·.extent) = s.linked.map (·.extent)
  mapped : roster t = roster s

theorem keys (h : SameSelectors s t) : objectWorldKeys t = objectWorldKeys s := by
  have e := congrArg (List.map (fun k : Nat × List (ObjectKey × Bool) => (k.1,k.2.map Prod.fst))) h.mapped
  simpa [objectWorldKeys,roster,roleKey,List.map_map,Function.comp_def] using e

theorem oldAbsence (h : SameSelectors s t) (empty : EmptyRoles s) : EmptyRoles t := by
  intro w hw r hr
  have mw : (w.1,w.2.map roleKey) ∈ roster s := h.mapped ▸ List.mem_map_of_mem hw
  obtain ⟨z,hz,e⟩ := List.mem_map.mp mw
  have rk : z.2.map roleKey = w.2.map roleKey := congrArg Prod.snd e
  have mem : roleKey r ∈ z.2.map roleKey := rk ▸ List.mem_map_of_mem hr
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  exact Bool.and_eq_true_iff.mp ((congrArg Prod.snd eq).symm.trans (Bool.and_eq_true_iff.mpr (empty z hz q hq)))

/-- The existing success equations for an emitted path role and its selector correspondence
    are distinct. The caller must establish both from the original file. -/
theorem prepared (src text : ByteArray) (ws : Words) (s t : PathNameSource)
    (opts : Options) (dest file : String)
    (wide : src[4]? = some 2) (little : src[5]? = some 1) (cpu : src[18]? = some 183)
    (changed : emit src ws ≠ src) (plain : text.data.contains 0 = false) (mode : opts.forceRpath = false)
    (reg : PathOccurrences.evidence src text false = .ok (.registered (some s)))
    (has : hasRequestRole s text = true) (single : PathOccurrences.multiple s = false)
    (fresh : pathNameSource (emit src ws) = .ok (some t))
    (effect : normalize t.meaning = setMeaning s.meaning text false)
    (geometry : SameSelectors s t)
    (ret : OriginalObjects src ws s ∧ EmptySections s.view ∧ EmptyRoles s)
    (ds : InitialLoadTail.Demand) (tail : InitialLoadTail.fromImage src = .ok ds)
    (placed : InitialLoadTail.placeWith true ds (emit src ws) = .ok (emit src ws))
    (reloc : retainRuntimeRelocations src (emit src ws) = .ok ())
    (os : ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src ws) = .ok b ∧ (a == b) = true) :
    pathOrNeededBytes (args text dest file) opts src (emit src ws) = .ok (emit src ws,some (emit src ws)) := by
  have want : PathOccurrences.goal src s text false = .ok (normalize t.meaning) := by
    simp [PathOccurrences.goal,single,visible_of_plain text plain,effect,setMeaning,pure,Except.pure]
  exact publishPair text src _ s t dest file opts wide little cpu changed plain mode reg has fresh want tail placed reloc os
    (plainVersions _ _ s t ret.2.2 geometry.view ret.2.1 (oldAbsence geometry ret.2.2) (shape_of_effect text effect))
    (noObjects _ _ geometry.view geometry.linked (keys geometry) ret.1)
end StoredPreflight
#print axioms StoredPreflight.prepared
