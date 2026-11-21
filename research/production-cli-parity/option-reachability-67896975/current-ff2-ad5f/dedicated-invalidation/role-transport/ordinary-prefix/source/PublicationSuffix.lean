import FilePrefix
open Patchelf Elf ClassView StoredNeeded I386Image CLI
namespace CacheRemoval
set_option linter.unusedSimpArgs false
theorem compaction_frame (src : ByteArray) (ws : Words) (v : View) (dyn : ClassView.Section)
 (allow : Licensed src ws (v.compactionReads dyn)) :
 ((v.compactionReads dyn).all fun r => r.bytes src == r.bytes (emit src ws))=true := by
 simp only [List.all_eq_true]
 intro r hr
 rw [emit_read allow hr]
 exact beq_self_eq_true _

/-- This is a continuation equation, not source eligibility: cache erasure is
    deliberately a separate, named obligation. -/
theorem cache_suffix {src out final : ByteArray} {v : View} {dyn : ClassView.Section}
 (mips : linuxMips32 src=true) (changed : (src != out)=true)
 (cached : ((noRuntimeCache src.size).run src).isOk=false)
 (seen : view src=.ok v) (dynamic : v.section src ".dynamic"=.ok dyn)
 (reads : ((v.compactionReads dyn).all fun r => r.bytes src == r.bytes out)=true)
 (erase : eraseDedicatedCacheAfter src out=.ok final) (alternative : Unit→Except String ByteArray) :
 cacheRemovalPublication src out alternative true=.ok final := by
 simp [cacheRemovalPublication,mips,changed,cached,seen,dynamic,reads,erase,need,bind,Except.bind,pure,Except.pure]

theorem publication_suffix {src out final : ByteArray} (dbg : Bool)
 (cache : cacheRemovalPublication src out (replacementAlternative MipsRemoval.args src) true=.ok final) :
 publishPathOrNeeded MipsRemoval.args (MipsRemoval.opts dbg) "INPUT" src out none
   (replacementAlternative MipsRemoval.args src) true =
 publishPathFile MipsRemoval.args (MipsRemoval.opts dbg) "INPUT" src final none := by
 simp only [publishPathOrNeeded,cache,show MipsRemoval.args.editsSearchPath=false from rfl,
 show MipsRemoval.args.replacements.isEmpty=true from rfl,Bool.not_true,Bool.false_eq_true,ite_false]
 rfl

theorem file_to_publisher (q : PrimaryResult src MipsRemoval.libs) (dbg : Bool)
 (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile "INPUT" w=.ok src w')
 (foreign : (src[4]? == some 1 || src[5]? == some 2)=true) (mips : linuxMips32 src=true)
 (cache : cacheRemovalPublication src (emit src q.words) (replacementAlternative MipsRemoval.args src) true=.ok final) :
 flagFile MipsRemoval.args (MipsRemoval.opts dbg) "INPUT" w=
 (publishPathFile MipsRemoval.args (MipsRemoval.opts dbg) "INPUT" src final none) w' := by
 rw [MipsRemoval.file_prefix src _ dbg w w' read foreign mips q.selected]
 exact congrFun (publication_suffix dbg cache) w'
end CacheRemoval
#print axioms CacheRemoval.file_to_publisher
