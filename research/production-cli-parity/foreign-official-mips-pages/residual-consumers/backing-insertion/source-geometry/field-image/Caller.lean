import Reached
import Scrub
open Patchelf Elf ClassView Patchelf.Research.Growth
namespace Fields

/-- The reached public MIPS growth branch reduces to its own finishing
    continuation at the same bytes on which the two source word proofs hold. -/
theorem allocator (src text : ByteArray) (page : Nat) (srcView : view src=.ok v)
    (cleanRoles : preflight v src=.ok (oldPath,reads)) (coveredPath : covered oldPath reads)
    (start : prepareInsertion src text 15 false none page false true none false false true=.ok (.placed p finish))
    (hp : Profile p m es) (dyn pool : ClassView.Section) (rows : Array Row) (hr : RowProfile p m es dyn.file rows)
    (fv : w.format=p.format) (pf : pool.file=m.file) (original : ByteArray)
    (payload : m.payload=original++text.push 0) (safe : StringTable.NoNullBytes text)
    (before : v.dynamicStrings src=.ok refs)
    (active : sourceRefs original text rows=.ok (refs.map fun (k,s) => if pathTag k then (15,text) else (k,s)))
    (oldTail : mipsPathResidual v src oldDyn oldPool=.ok (sourceTail p es dyn.file rows.size,names))
    (dormant : sourceRefs original text (sourceTail p es dyn.file rows.size)=.ok names) :
    ∃ out, p.emit=.ok out ∧
      insertDynamicString src text 15 false none page false true (mipsPath := true)=finish out ∧
      mipsGrowthWith src text 15 (fun b => insertDynamicString b text 15 false none page false true (mipsPath := true)) =
        mipsGrowthWith src text 15 (fun _ => finish out) ∧
      (do refStrings (pool.file.bytes out) (← w.format.rows out dyn.file))=
        (v.dynamicStrings src).map (fun rs => rs.map fun (k,s) => if pathTag k then (15,text) else (k,s)) ∧
      mipsPathResidual w out dyn pool=mipsPathResidual v src oldDyn oldPool := by
  obtain ⟨out,emit,live,tail⟩ := reopened p m es hp w dyn pool rows hr fv pf original text payload safe active dormant
  have allocate : insertDynamicString src text 15 false none page false true (mipsPath := true)=finish out := by
    simp only [insertDynamicString,start,bind,Except.bind,Insertion.run,emit]
  refine ⟨out,emit,allocate,?_,?_,tail.trans oldTail.symm⟩
  · have cleaned := sourceClean cleanRoles coveredPath
    unfold mipsGrowthWith
    cases h : mipsPathVersions src <;> simp only [srcView,cleaned,allocate,bind,Except.bind]
  · rw [before]; exact live
end Fields
#print axioms Fields.allocator
