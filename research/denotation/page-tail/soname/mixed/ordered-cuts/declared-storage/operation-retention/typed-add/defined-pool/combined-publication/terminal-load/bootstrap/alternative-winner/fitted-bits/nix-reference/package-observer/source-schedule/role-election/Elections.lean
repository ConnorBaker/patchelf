import Dispatch
import Read
import RowPair
open Patchelf Elf ClassView StoredNeeded SourceWindow FixedOrigin.GrowingNames
namespace StoredDispatch
structure Header (src : ByteArray) (ws : Words) where
  v : View
  original : pathNameSource src = fields v v.format src
  fresh : pathNameSource (emit src ws) = fields v v.format (emit src ws)
  elected : elections v v.format (emit src ws) = elections v v.format src

private theorem elections_licensed (h : Licensed src ws (programReads v)) :
    elections v v.format (emit src ws) = elections v v.format src := by
  have rows : (List.range v.segments.size).map (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) =
      (List.range v.segments.size).map (fun i => v.format.field src v.format.program (v.phBase i)) := by
    apply List.map_congr_left
    intro i hi
    funext k
    have m : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
    exact DormantFrame.read_licensed src ws _ h _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨k,m,rfl⟩⟩) _
  simp only [elections,activeWorlds,phtWorlds,rows]

def header (src : ByteArray) (ws : Words) : E (Header src ws) := do
  let ⟨v,parsed⟩ ← marked (view src)
  let ⟨g,found⟩ ← marked (identify src)
  let f := v.format
  let ⟨same⟩ ← StoredSections.demand (g=f) "original ELF identification"
  have id := found.trans (congrArg Except.ok same)
  let ⟨pass⟩ ← StoredSections.demand (eligible f src=false) "unsupported original path-name class"
  let ⟨h⟩ ← StoredSections.demand (Licensed src ws (DormantFrame.footprint src f)) "ELF view fields change"
  let ⟨p⟩ ← StoredSections.demand (Licensed src ws (programReads v)) "active program table fields change"
  have bytesEq : (emit src ws).extract 0 16=src.extract 0 16 := emit_read h
    (show (⟨0,16⟩ : Span) ∈ DormantFrame.footprint src f by simp [DormantFrame.footprint])
  have field (k : Slot) : f.field (emit src ws) f.header 0 k = f.field src f.header 0 k := by
    apply DormantFrame.read_licensed _ _ _ h
    have mem : f ∈ DormantFrame.formats := by rcases f with ⟨a,b⟩; cases a <;> cases b <;> simp [DormantFrame.formats]
    have slot : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
    simp only [DormantFrame.footprint,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨f,mem,k,slot,rfl⟩))
  have oldId := (DormantFrame.identify_prefix src).trans id
  have freshId := (congrArg identify bytesEq).trans oldId
  have valid : eligible f (emit src ws)=false := by simpa only [eligible,emit_size,field] using pass
  have freshView := (DormantFrame.view_emit_footprint _ _ _ id h).trans parsed
  return ⟨v,(actual_core oldId pass parsed).trans (exactCore _ _ _),
    (actual_core freshId valid freshView).trans (exactCore _ _ _),elections_licensed p⟩
end StoredDispatch
