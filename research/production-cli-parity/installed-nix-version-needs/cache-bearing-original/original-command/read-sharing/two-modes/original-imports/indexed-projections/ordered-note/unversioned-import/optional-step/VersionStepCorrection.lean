import VersionFrames
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet
namespace CacheFitImage
def stepFromNew (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) (acc : List Span) :
    Except String {next // rawStep (emit src ws) v r acc=.ok (.yield next)} := do
  let ⟨entries,seen⟩ ← recordsFrom src ws v r
  let sourceStep := versionStep src.size (fun ls => v.runtimeOrigin (some ls) src)
    (fun ls => v.runtimeBytes (some ls) src) (fun _ => .ok entries) r acc
  let ⟨frame⟩ ← (show Except String (PLift (rawStep (emit src ws) v r acc = sourceStep)) from do
    if h : r.rows.any (·.1 == 0x6ffffff0) then
      let ⟨va,found⟩ ← marked (dynamicValue r.rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM")
      let n := (r.symbols.foldl (fun m syms => max m syms.size) 0)*2
      let ⟨_,left,right⟩ ← CacheRoles.sharedRead src ws v v r.layers r.layers va n
      return ⟨by
        dsimp only [rawStep,sourceStep,versionStep]
        simp only [seen,emit_size,RuntimePathStop.sameOrigin,found,bind,Except.bind]
        dsimp only [n] at left right
        rw [right,left]⟩
    else
      return ⟨by simp only [rawStep,sourceStep,versionStep,seen,emit_size,
        RuntimePathStop.sameOrigin,h,Bool.false_eq_true,if_false,bind,Except.bind]⟩)
  let ⟨.yield next,result⟩ ← marked sourceStep | throw "unexpected runtime version stop"
  return ⟨next,frame.trans result⟩

end CacheFitImage
#print axioms CacheFitImage.stepFromNew
