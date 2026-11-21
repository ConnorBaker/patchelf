import DependentFile
import BalancedEffect
open Patchelf Elf CLI ClassView OrderedAdd I386Image StoredNeeded
open DirectRemoval (options writeOutput ioLeft)
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1800000
namespace BalancedSource
def fromSource (src n : ByteArray) (context : Span) : Except String {out : ByteArray //
    (∃ before, dependencyReadings src context=.ok before ∧
      dependencyReadings out context=.ok (before.map (action n).apply) ∧ ∀ xs ∈ before, xs.count n=1) ∧
    (∀ dest, checkDependencyRequest src out context (args n dest) (action n)=.ok ()) ∧
    ∀ dest dbg path io next, IO.FS.readBinFile path io=.ok src next →
      flagFile (args n dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next} := do
  let ⟨elf32⟩ ← demand ((src[4]? == some 1)=true) "expected ELF32"
  let ⟨im⟩ ← demand (linuxMips32 src=false) "expected non-MIPS"
  let ⟨cursor⟩ ← demand (dependencyCursor src=some context) "original external dependency selector"
  let g ← obtainPlan src n context
  return ⟨g.out,⟨g.initial,g.original,g.result,g.unique⟩,g.checks,by
    intro dest dbg path io next read
    obtain ⟨_,a⟩ := g.inputCache
    obtain ⟨_,b⟩ := g.finalCache
    exact DependencyPublication.reached (.balanced n) src g.out context dest dbg path io next read elf32 im cursor a b
      (DependencyPublication.changed _ _ _ _ g.original g.changed) g.selected (g.checks dest)⟩
end BalancedSource
#print axioms BalancedSource.fromSource
