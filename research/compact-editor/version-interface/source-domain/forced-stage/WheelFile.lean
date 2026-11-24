import Compound
import WheelStage
import ProjectedPath
open Editor Header Dynamic CommandLaw FileReading
namespace Wheel
structure Publication (src : ByteArray) (file old new path : String) where
  firstWrites : Writes
  secondWrites : Writes
  firstEdit : ∀ page, edit src (setSearchPath true path.toUTF8) page = .ok (emit src firstWrites)
  dependencies : let mid := emit src firstWrites
    Delivered mid (emit mid secondWrites) (replaceNeeded [(old.toUTF8,new.toUTF8)])
  named : printPath? (emit (emit src firstWrites) secondWrites) = .ok (some path.toUTF8)
  changed : emit (emit src firstWrites) secondWrites ≠ src
  published : ∀ w env wr, file.startsWith "-" = false → path.startsWith "@" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
    mainBytes ((args file old new path).map String.toUTF8) w = (do
      try writeOutput file (emit (emit src firstWrites) secondWrites); return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr

def construct (src : ByteArray) (file old new path : String) : Option (Publication src file old new path) := do
  let ⟨firstWrites,stage,finish⟩ ← first src file old new path
  let mid := emit src firstWrites
  let ⟨secondWrites,dependencies⟩ ← second mid old.toUTF8 new.toUTF8
  let out := emit mid secondWrites
  let ⟨named⟩ ← retainedPath mid secondWrites path.toUTF8
  let ⟨unmarked⟩ ← verified (cacheMarker mid = false)
  let both := replaceNeeded [(old.toUTF8,new.toUTF8)] ∘ setSearchPath true path.toUTF8
  let ⟨names,original⟩ ← acquire (observe src)
  let ⟨changes⟩ ← verified (names.map both ≠ names)
  have different : out ≠ src := by
    obtain ⟨xs,was,now⟩ := edit_then_reads (stage none) dependencies.1
    obtain rfl := Except.ok.inj (was.symm.trans original)
    intro eq
    change observe out = .ok (xs.map both) at now
    rw [eq,original] at now
    exact changes (Except.ok.inj now).symm
  have remaining : afterPath mid old.toUTF8 new.toUTF8 path.toUTF8 = pure out := by
    have edited : edit mid (replaceNeeded [(old.toByteArray,new.toByteArray)]) = .ok out := dependencies.1
    have extracted : printPath? out = .ok (some path.toByteArray) := named
    simp [afterPath,ResolutionCache.edit,unmarked,edited,extracted,IO.ofExcept]
  return ⟨firstWrites,secondWrites,stage,dependencies,named,different,by
    intro w env wr plain literal quiet read
    rw [finish w env wr plain literal quiet read,remaining]
    simp [publication,fileErrors,different,bne,catchIO,bindIO]
    simp only [← bind_pure_comp,bindIO]
    cases writeOutput file out wr <;> fileResult⟩
end Wheel
