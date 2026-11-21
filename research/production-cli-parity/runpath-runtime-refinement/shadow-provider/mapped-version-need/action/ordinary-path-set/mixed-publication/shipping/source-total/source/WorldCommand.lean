import WorldFinish
import CoveredWorld
import ShippingCommand
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements NeededReplacement
namespace Mixed
theorem world_write {w w' : Void IO.RealWorld} (file : System.FilePath) (opts : Options)
    (read : IO.FS.readBinFile file w = .ok src w') (mode : opts.forceRpath=false)
    (header : src[4]? = some 1) (foreign : linuxMips32 src = false)
    (orig : elect src = .ok (some s)) (seen : view src = .ok v) (abi : v.linuxI386 src = true)
    (rd : interpret src = .ok obs) (one : effectivePairs names s.dependencies = [(old,text)])
    (req : fixedPath s (some (29,"$ORIGIN/a".toUTF8)) names = .ok ())
    (evidence : PathOccurrences.evidence src "$ORIGIN/a".toUTF8 false = .ok (.registered none))
    (path : PLift (∀page keep, setClassPath src "$ORIGIN/a".toUTF8 false none page keep = .ok src))
    (cacheReads : ∃ ss st, (noRuntimeCache src.size).run src = .ok ((),ss) ∧ (noRuntimeCache dst.size).run dst = .ok ((),st))
    (ob : osPathPayloads src = .ok #[]) (oa : osPathPayloads dst = .ok #[])
    (selection : foreignReplaceWithSpelling src names 4096 = .ok dst) :
    flagFile (args false) opts file w = (do
      Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
      written (opts.outputPath.getD file) dst
      if src != dst then warnKeptSymbol src dst) w' := by
  rw [dispatch file read header opts mode path]
  have rep : foreignPathFlags (args false) src = pure dst := by
    change (do let _ ← (pure PUnit.unit : IO Unit)
               let bytes ← IO.ofExcept (foreignReplaceWithSpelling src names 4096)
               let out ← (pure bytes : IO ByteArray)
               pure out) = _
    rw [selection]
    rfl
  rw [rep]
  have done := finish_world opts file mode header foreign orig seen abi rd one req evidence cacheReads ob oa selection
  change (Patchelf.Log.debug _ >>= fun _ => publishPathOrNeeded (args false) opts file src dst) w' = _
  rw [done]
end Mixed
#print axioms Mixed.world_write
