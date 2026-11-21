import WriteSuffix
import EraseAfterSource
open Patchelf Elf ClassView StoredNeeded I386Image CLI
namespace CacheRemoval
structure OrdinaryCacheSuccess (src : ByteArray) where
  primary : PrimaryResult src MipsRemoval.libs
  final : ByteArray
  cache : cacheRemovalPublication src (emit src primary.words)
    (replacementAlternative MipsRemoval.args src) true=.ok final
  roles : ∀ dbg, publishedMipsRoles MipsRemoval.args (MipsRemoval.opts dbg)
    src final MipsRemoval.action=.ok ()
  command : ∀ dbg w w', IO.FS.readBinFile "INPUT" w=.ok src w' →
    flagFile MipsRemoval.args (MipsRemoval.opts dbg) "INPUT" w=MipsRemoval.write final w'
  named : (do (← view final).dynamicStrings final)=
    .ok (keptDynamicStrings MipsRemoval.libs false primary.before)
  runtime : (do let v ← view final; runtimeStrings v final)=
    .ok (keptDynamicStrings MipsRemoval.libs false primary.before)
  absent : ∃ ss, (noRuntimeCache final.size).run final=.ok ((),ss)
  notes : retainedNotes final=retainedNotes src
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
/-- A changed literal dependency command is qualified entirely on its original
file and planned assignments. Cache-free/NOTE/role interpretations of its actual
published bytes are derived by the component constructors. IO read and the
existing write/chmod behavior remain explicit in the command equation. -/
def ordinaryCacheSource (src : ByteArray) : Except String (OrdinaryCacheSuccess src) := do
  let q ← primary src MipsRemoval.libs
  let ⟨mips⟩ ← demand (linuxMips32 src=true) "requires Linux MIPS32 source"
  let ⟨foreign⟩ ← demand ((src[4]? == some 1 || src[5]? == some 2)=true) "requires foreign class dispatch"
  let ⟨cached⟩ ← demand (((noRuntimeCache src.size).run src).isOk=false) "requires original runtime cache"
  let ⟨v,seen⟩ ← marked (view src)
  let ⟨dyn,dynamic⟩ ← marked (v.section src ".dynamic")
  let ⟨allow⟩ ← demand (Licensed src q.words (v.compactionReads dyn)) "dependency edit conflicts with original compaction reads"
  let ⟨changed⟩ ← demand ((q.words.any fun w => !(w.1.bytes src==w.2))=true) "dependency plan must change an original cell"
  let e ← erasureSource src MipsRemoval.libs
  let ws := e.cache.val.words++e.dependency.words
  let m := model src ws e.dependency.source.format
  let ⟨frame⟩ ← m.enroll
  let ⟨linked,linkedRead⟩ ← linkedRemoval src ws e.dependency.source.format MipsRemoval.libs
  let ⟨direct,directRead⟩ ← directRemoval src ws e.dependency.source.format MipsRemoval.libs
  let ⟨refs⟩ ← demand (linked=q.before ∧ direct=q.before) "final source dependency references differ"
  have words : q.words=e.dependency.words := by
    obtain ⟨p,planned,pwords,_⟩ := q.planned
    have same := Except.ok.inj (planned.symm.trans e.planned)
    exact pwords.symm.trans (congrArg (·.words) same)
  have changedBytes : src≠emit src q.words := by
    intro eq
    obtain ⟨w,mem,different⟩ := List.any_eq_true.mp changed
    have at_ := emit_word allow mem
    rw [←eq] at at_
    simp [at_] at different
  have edited : (src != emit src q.words)=true := by simpa only [bne_iff_ne] using changedBytes
  let final := e.cache.val.output (emit src q.words)
  have erased : eraseDedicatedCacheAfter src (emit src q.words)=.ok final := by
    simpa only [final,words] using e.success
  have cache := cache_suffix mips edited cached seen dynamic (compaction_frame src q.words v dyn allow)
    erased (replacementAlternative MipsRemoval.args src)
  have roles : ∀ dbg, publishedMipsRoles MipsRemoval.args (MipsRemoval.opts dbg)
      src final MipsRemoval.action=.ok () := by
    intro dbg
    simpa only [final,words] using e.publication MipsRemoval.args (MipsRemoval.opts dbg)
  return ⟨q,final,cache,roles,by
    intro dbg w w' read
    rw [file_to_publisher q dbg w w' read foreign mips cache]
    exact congrFun (MipsRemoval.final_write src final dbg (roles dbg)) w',by
      simpa only [final,words,scheduled,refs.1] using linkedRead,by
      have viewFinal : view final=.ok m.v := by
        rw [show final=emit src ws from by simp only [final,words,scheduled,ws]]
        exact fixed_out ▸ m.parsed frame
      rw [viewFinal]
      simpa only [Bind.bind,Except.bind,final,words,scheduled,refs.2] using directRead,by
      simpa only [final,words] using e.absent,by
      simpa only [final,words] using e.notes⟩
end CacheRemoval
#print axioms CacheRemoval.ordinaryCacheSource
