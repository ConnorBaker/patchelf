import SpellingMapped
import SpellingSections
import Elections
open Patchelf Elf ClassView StoredNeeded StoredDispatch

namespace SpellingRoles

def world (f : PathNameRole → α) (w : Nat × List PathNameRole) := (w.1,w.2.map f)

def oneWorld (src : ByteArray) (ws : Words) (pairs : List Names) (v : View)
    (w : Nat × List (List LoadPages × Nat)) :
    E (Both (inWorld v v.format src w) (inWorld v v.format (emit src ws) w)
      (world (value pairs)) (world readValue)) := do
  let ⟨bs,as,hb,ha,observed⟩ ← pairedList w.2
    (fun (ls,o) => StoredMeaning.mappedRole v v.format src ls o)
    (fun (ls,o) => StoredMeaning.mappedRole v v.format (emit src ws) ls o)
    (value pairs) readValue fun (ls,o) => mapped src ws pairs v ls o
  return ⟨(w.1,bs),(w.1,as),by simp only [inWorld,appendM_nil,hb]; rfl,
    by simp only [inWorld,appendM_nil,ha]; rfl, Prod.ext rfl observed⟩

def fromWorlds (src : ByteArray) (ws : Words) (pairs : List Names) (v : View)
    (replay : elections v v.format (emit src ws)=elections v v.format src) :
    E (Both (readWorlds v v.format src) (readWorlds v v.format (emit src ws))
      (List.map (world (value pairs))) (List.map (world readValue))) := do
  if hd : v.segments.any (·.kind == 2) then
    let ⟨ws',hw⟩ ← marked (elections v v.format src)
    let ⟨a,b,old,fresh,rel⟩ ← pairedList ws' _ _ _ _ (oneWorld src ws pairs v)
    return ⟨a,b,by simp only [readWorlds,hd,↓reduceIte,hw,bind,Except.bind,appendM_nil];exact old,
      by simp only [readWorlds,hd,↓reduceIte,replay,hw,bind,Except.bind,appendM_nil];exact fresh,rel⟩
  else return ⟨[],[],by simp [readWorlds,hd];rfl,by simp [readWorlds,hd];rfl,rfl⟩

private theorem wanted_eq (pairs : List Names) (s : PathNameMeaning) :
    NeededSpelling.wanted pairs s = MappedPathSet.mapStrings (Array.map (nameAction pairs)) s := by
  unfold NeededSpelling.wanted
  apply congrArg (fun f => MappedPathSet.mapStrings f s)
  funext rs
  apply Array.map_congr_left
  intro x _
  cases x
  rfl

structure Denotes (src : ByteArray) (ws : Words) (pairs : List Names) where
  original : PathNameSource
  source : pathNameSource src = .ok (some original)
  emitted : pathNameRoles (emit src ws) = .ok (some (NeededSpelling.wanted pairs original.meaning))

/-- Elect the original roles and license their selectors, counted symbol names and
    required C strings. Both actual file interpretations follow from these source facts. -/
def qualify (src : ByteArray) (ws : Words) (pairs : List Names) : E (Denotes src ws pairs) := do
  let h ← header src ws
  let ⟨(s,t),oldS,newS,linked⟩ ← Sections.fromOriginal src ws pairs h.v h.v.format
  let ⟨bs,as,oldW,newW,same⟩ ← fromWorlds src ws pairs h.v h.elected
  let a : PathNameSource := ⟨h.v,s.2,s.1,bs⟩
  let b : PathNameSource := ⟨h.v,t.2,t.1,as⟩
  have old : pathNameSource src = .ok (some a) := h.original.trans (by
    rw [StoredDispatch.fields,oldS]; change (readWorlds _ _ _ >>= _) = _; rw [oldW];rfl)
  have fresh : pathNameSource (emit src ws) = .ok (some b) := h.fresh.trans (by
    rw [StoredDispatch.fields,newS]; change (readWorlds _ _ _ >>= _) = _; rw [newW];rfl)
  have syms := congrArg (List.map fun (w : Nat × List (DeclaredSymbolNames × PathStrings)) =>
    (w.1,w.2.map Prod.fst)) same
  have paths := congrArg (List.map fun (w : Nat × List (DeclaredSymbolNames × PathStrings)) =>
    (w.1,w.2.map Prod.snd)) same
  return ⟨a,old,by
    rw [pathNameRoles,fresh]
    change Except.ok (some b.meaning) = Except.ok (some (NeededSpelling.wanted pairs a.meaning))
    apply congrArg (fun m : PathNameMeaning => Except.ok (some m))
    rw [wanted_eq]
    unfold MappedPathSet.mapStrings
    apply (PathNameMeaning.mk.injEq ..).mpr
    refine ⟨?_,?_,?_⟩
    · exact Prod.ext linked.symbols (by simpa [b,a,PathNameSource.meaning,List.map_map,Function.comp_def,world,value,readValue] using syms)
    · simpa [b,a,PathNameSource.meaning,Array.map_map,Function.comp_def] using linked.strings
    · simpa [b,a,PathNameSource.meaning,List.map_map,Function.comp_def,world,value,readValue] using paths⟩

deriving instance DecidableEq for PathNameMeaning

def qualifyFor (src : ByteArray) (ws : Words) (pairs : List Names) (want : PathNameMeaning) :
    E (PLift (pathNameRoles (emit src ws) = .ok (some want))) := do
  let ⟨s,_,actual⟩ ← qualify src ws pairs
  let ⟨same⟩ ← insist (NeededSpelling.wanted pairs s.meaning=want) "different original role request"
  return ⟨same ▸ actual⟩

end SpellingRoles

#print axioms SpellingRoles.qualifyFor
