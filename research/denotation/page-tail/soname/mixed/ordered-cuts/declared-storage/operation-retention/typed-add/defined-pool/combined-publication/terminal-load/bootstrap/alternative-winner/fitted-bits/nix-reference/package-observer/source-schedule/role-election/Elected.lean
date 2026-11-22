import Elections
import WorldPairs
import StoredSections
import Requested
open Patchelf Elf ClassView StoredNeeded MappedPathSet SourceWindow
namespace StoredDispatch

abbrev Value := (VersionSupport.ObjectKey × Bool) × DeclaredSymbolNames × PathRoleValue (Option ByteArray)

structure Pair (src : ByteArray) (ws : Words) (raw : ByteArray) where
  original : PathNameSource
  fresh : PathNameSource
  before : pathNameSource src = .ok (some original)
  after : pathNameSource (emit src ws) = .ok (some fresh)
  effect : normalize fresh.meaning=setMeaning original.meaning raw false
  selectors : StoredPreflight.SameSelectors original fresh

def resolve (src : ByteArray) (ws : Words) (raw : ByteArray) : E (Pair src ws raw) := do
  let h ← header src ws
  let ⟨(s,t),oldS,newS,linked⟩ ← StoredSections.fromOriginal src ws raw h.v h.v.format
  let ⟨bs,as,oldW,newW,same⟩ ← fromWorlds src ws raw h.v h.elected
  let a : PathNameSource := ⟨h.v,s.2,s.1,bs⟩
  let b : PathNameSource := ⟨h.v,t.2,t.1,as⟩
  return ⟨a,b,h.original.trans (by rw [fields,oldS]; change (readWorlds _ _ _ >>= _) = _;rw [oldW];rfl),
    h.fresh.trans (by rw [fields,newS];change (readWorlds _ _ _ >>= _) = _;rw [newW];rfl),
    by
      have syms := congrArg (List.map fun (w : Nat × List Value) => let (p,rs) := w;  (p,rs.map fun (r : Value) => r.2.1)) same
      have paths := congrArg (List.map fun (w : Nat × List Value) => let (p,rs) := w;  (p,rs.map fun (r : Value) => r.2.2)) same
      simp only [List.map_map,Function.comp_def,worldValue,roleValue] at syms paths
      exact requested a b raw (Prod.ext linked.symbols syms) linked.strings paths,
    by
      have keys := congrArg (List.map fun (w : Nat × List Value) => let (p,rs) := w;  (p,rs.map Prod.fst)) same
      simp only [List.map_map,Function.comp_def,worldValue,roleValue] at keys
      exact ⟨rfl,linked.extents,keys⟩⟩
end StoredDispatch
