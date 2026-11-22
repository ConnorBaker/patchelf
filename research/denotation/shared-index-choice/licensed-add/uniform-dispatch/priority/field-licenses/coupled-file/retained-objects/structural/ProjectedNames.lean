import SymbolRoles
open Patchelf Elf ClassView MappedPathSet StoredNeeded CoupledSupport EarlierRoot
namespace CoupledNames
private theorem meaning (old t : PathNameSource) (text : ByteArray)
    (symbols : t.meaning.symbols=old.meaning.symbols)
    (sites : OrdinaryImage.roles observePathRole t=OrdinaryImage.roles (OrdinaryNames.requested text) old) :
    normalize t.meaning=mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some text)]) old.meaning := by
  let f := fun r : PathRoleValue (Option ByteArray) => r.retained++r.paths
  let join := fun (v : Array (PathRoleValue (Option ByteArray)) × List (Nat × List (PathRoleValue (Option ByteArray)))) =>
    (v.1.map f,v.2.map fun (p,rs) => (p,rs.map f))
  have result := congrArg join sites
  simp only [OrdinaryImage.roles,join,Array.map_map,List.map_map,Function.comp_def] at result
  unfold normalize mapStrings
  congr 1
  · simpa [PathNameSource.meaning,Array.map_map,Function.comp_def,f,OrdinaryNames.requested] using congrArg Prod.fst result
  · simpa [PathNameSource.meaning,List.map_map,Function.comp_def,f,OrdinaryNames.requested] using congrArg Prod.snd result

def fromOriginal (q : Offer src text) (s : PathNameSource) (hs : pathNameSource src=.ok (some s)) :
    E {t // pathNameSource (emit src q.ws)=.ok (some t) ∧
      normalize t.meaning=mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some text)]) s.meaning} := do
  let ⟨t,ht,syms⟩ ← OrdinaryNames.reopen q s hs
  let ⟨sites⟩ ← OrdinaryNames.fromOriginal (Original2038.image q s hs) text t ht
  return ⟨t,ht,meaning s t text syms sites⟩
end CoupledNames
