import WriteSuffix
import Useful
open Patchelf Elf ClassView StoredNeeded CLI
namespace CacheRemoval
/-- Composition at the actual source/file boundary. The last two hypotheses
    are outstanding continuation certificates, not admission criteria. -/
theorem ordinary_conditional (h : primary src MipsRemoval.libs=.ok q) (dbg : Bool)
 (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile "INPUT" w=.ok src w')
 (foreign : (src[4]? == some 1 || src[5]? == some 2)=true) (mips : linuxMips32 src=true)
 (cache : cacheRemovalPublication src (emit src q.words) (replacementAlternative MipsRemoval.args src) true=.ok final)
 (roles : publishedMipsRoles MipsRemoval.args (MipsRemoval.opts dbg) src final MipsRemoval.action=.ok ()) :
 (∃ out, verifiedPrimary src MipsRemoval.libs=.ok out ∧ removeMipsOrPrimary src MipsRemoval.libs false=.ok out.val) ∧
 flagFile MipsRemoval.args (MipsRemoval.opts dbg) "INPUT" w=MipsRemoval.write final w' := by
 refine ⟨source_useful h,?_⟩
 rw [file_to_publisher q dbg w w' read foreign mips cache]
 exact congrFun (MipsRemoval.final_write src final dbg roles) w'
end CacheRemoval
#print axioms CacheRemoval.ordinary_conditional
