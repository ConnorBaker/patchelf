import PrefixInterval
open Patchelf Elf ClassView StoredNeeded Research Research.Growth Research.ClassWrites Research.ProductionInsertion PoolAppend
namespace PrefixFamily
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
private theorem bindLeft {a b : Except ε α} {k : α → Except ε β} (eq : a=b) : a.bind k=b.bind k := eq ▸ rfl

theorem owners (o : Source src old) (text : ByteArray) :
    SymbolOwners.selections o.v src #[(atText o text).move] = SymbolOwners.selections o.v src #[o.move] := by
  unfold SymbolOwners.selections SymbolOwners.foldOwners
  simp only [Array.find?_singleton]
  congr 1
  congr 1
  funext s acc
  split
  · simp only [bind]
    congr 1
    funext _
    apply bindLeft
    congr 1
    funext i st
    by_cases matchIndex : (o.move.index == o.v.format.field src o.v.format.symbol (s.file.pos+i*o.v.format.symbol.size) .link)=true
    all_goals simp only [show (atText o text).move.index=o.move.index from rfl,matchIndex,if_true,if_false]; rfl
  · rfl
end PrefixFamily
