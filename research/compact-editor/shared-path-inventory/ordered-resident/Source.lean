import SourceFile
import Std.Data.Iterators.Lemmas.Producers.Range
import Init.Data.Iterators.Lemmas.Consumers.Loop
open Editor Header Dynamic FileReading
open private licensedWord retainIndices require from Editor.Dynamic

namespace OrderedNames
theorem offers {src pool name : ByteArray} {spans : List Area} {pos width : Nat} :
    (licensedWord src pool name spans pos width).isSome ↔ ∃ i < pool.size, pool[i]? = some (name[0]?.getD 0) ∧ i < 256^width ∧
      preserves src spans [(pos,(format src).encode i width)] ∧
      (StringPool.lookup pool i).toOption = some name := by
  simp [licensedWord,← Std.Iter.find?_toList,List.find?_isSome,Std.Rco.mem_toList_iff_mem,Std.Rco.mem_iff,and_assoc]

/-- The ordered assignments are obtained before publication from the source and request. -/
def file (src : ByteArray) (old new : String) : Option {ws : Writes //
    Wheel.Delivered src (emit src ws) (replaceNeeded [(old.toUTF8,new.toUTF8)]) ∧
    ∀ (name : String) w env wr, name.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile name env = .ok src wr →
      mainBytes ((Resident.args name old new).map String.toUTF8) w = CommandLaw.writeResult name (emit src ws) wr} := do
  let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
  let ⟨(_,ws),action⟩ ← Wheel.ticket src old.toUTF8 new.toUTF8
  let ⟨head⟩ ← verified ((Header.check src).toOption = some ())
  let ⟨before,recorded⟩ ← Wheel.acquire (observe src)
  let ⟨changed⟩ ← verified (before.map req ≠ before)
  let ⟨uncached⟩ ← verified (cacheMarker src = false)
  have diff : emit src ws ≠ src := by
    obtain ⟨_,h,j⟩ := action.1.2.1
    cases Except.ok.inj (h.symm.trans recorded)
    intro e; rw [e,h] at j; exact changed (Except.ok.inj j).symm
  return ⟨ws,action.1,fun name _ _ _ plain quiet input =>
    Resident.file name old new plain (okOfSome head) uncached diff action.1.1 quiet input⟩
end OrderedNames
