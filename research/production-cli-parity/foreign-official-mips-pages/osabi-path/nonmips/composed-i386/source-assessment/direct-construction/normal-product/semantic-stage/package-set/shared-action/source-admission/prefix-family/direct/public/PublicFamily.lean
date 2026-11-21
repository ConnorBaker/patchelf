import PublicSites
import DirectFamily
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend I386Construction
namespace PrefixFamily
structure PackageReads (o : Source src raw) (owner : Words) (tab sz tag : Nat) (refs : StringRefs) (code : UInt8) where
  layout : LayoutReads o owner tab sz tag refs
  extra : More (numbered o owner tab sz tag) (numericRows o tab sz tag) o.v src raw code layout.rights
  names : Nine o tab sz tag
  header : src[4]?=some 1 ∧ src[5]?=some 1 ∧ (Format.mk false (src[5]?==some 2)).field src
    (Format.mk false (src[5]?==some 2)).header 0 .machine=3
  sameABI : (code==src[7]!)=true

theorem publishPrepared (o : Source src old) (text : String) (linux force : Bool) (owner : Words)
    (owned : SymbolOwners.selections o.v src #[o.move]=.ok owner)
    (q : Prepared (atText o text.toUTF8) (if force then 15 else 29) 4096)
    (h : (atText o text.toUTF8).prepare (if force then 15 else 29) 4096=.ok q)
    (d : q.stage.delta=4096) (rt : q.tab=tab) (rs : q.sizeRow=sz) (refEq : q.refs=refs)
    (reads : PackageReads (atText o text.toUTF8) owner tab sz (if force then 15 else 29) refs (if linux then 3 else 0)) :
    ∃ out, mainCommand src text linux force=.ok out ∧ Published src out.val text linux force := by
  let t := atText o text.toUTF8
  let tag := if force then 15 else 29
  let code : UInt8 := if linux then 3 else 0
  obtain ⟨xs,read,w⟩ := scheduled h
  have ow := Except.ok.inj (read.symm.trans ((owners o text.toUTF8).trans owned)); subst xs
  have model : q.stage.model t=numbered t owner tab sz tag := by unfold Stage.model numbered; rw [w,d,rt,rs]
  have rows : q.rows t=numericRows t tab sz tag := by unfold Prepared.rows numericRows; rw [rt,rs]
  have resource : ∃ g : ReadRights (q.stage.model t) (q.rows t) t.v src, Nonempty (More _ _ _ _ text.toUTF8 code g) := by
    rw [model,rows]; exact ⟨reads.layout.rights,⟨reads.extra⟩⟩
  obtain ⟨g,⟨extra⟩⟩ := resource
  obtain ⟨out,hout⟩ := constructed_at t q (reelect o text.toUTF8) h g (by rw [refEq]; exact reads.layout.names)
    (by rw [rt,rs]; exact reads.layout.keys) (by rw [rt,rs]; exact reads.names) extra
  have qual : ∃ v, qualified src text.toUTF8 force code=.ok v := by
    obtain ⟨cl,le,mach⟩ := reads.header
    have abi : (code==src[7]!)=true := reads.sameABI
    unfold qualified header
    simp only [read_ok t.viewRead,granted (And.intro cl (And.intro le mach)),dif_pos abi,bind,Except.bind,pure,Except.pure]
    unfold qualifiedAt
    change ∃ v, (constructed src src text.toUTF8 t.v tag 4096 code t.viewRead >>= _)=.ok v
    rw [hout]; exact ⟨_,rfl⟩
  obtain ⟨res,held⟩ := qual
  have choice := preferredChoice held
  have success : ∃ out, mainCommand src text linux force=.ok out := by
    unfold mainCommand; rw [choice]; exact ⟨_,rfl⟩
  obtain ⟨out,ok⟩ := success
  exact ⟨out,ok,out.property⟩

theorem published_at (o : Source src old) (i : Interval o limit) (r : Original o limit)
    (cells : Cells o limit r.tab r.sz o.ids.size) (text : String) (linux force : Bool)
    (bound : text.toUTF8.size≤limit) (nz : text.toUTF8.isEmpty=false)
    (virt : o.virtualEnd=134513976) (cut : o.cut=1336) (poolLen : o.pool.file.len=74)
    (align : o.v.format.field src o.v.format.program (o.v.phBase o.load) .alignment=4096)
    (other : ∀ k<o.v.segments.size, k≠o.load → let p := o.v.format.field src o.v.format.program (o.v.phBase k)
      p .kind=1 → p .address=134518072 ∧ p .memorySize=292 ∧ p .alignment=4096)
    (limitBound : limit≤2685) (owner : Words) (owned : SymbolOwners.selections o.v src #[o.move]=.ok owner)
    (reads : PackageReads (atText o text.toUTF8) owner r.tab r.sz (if force then 15 else 29) r.refs (if linux then 3 else 0)) :
    ∃ out, mainCommand src text linux force=.ok out ∧ Published src out.val text linux force := by
  let t := atText o text.toUTF8
  let tag := if force then 15 else 29
  let code : UInt8 := if linux then 3 else 0
  have mode : tag=15 ∨ tag=29 := by cases force <;> decide
  obtain ⟨q,h,d⟩ := prepare_at o i r cells text.toUTF8 bound nz mode virt cut poolLen align other limitBound
  have rt := Except.ok.inj (q.strtab.symm.trans r.tabRead)
  have rs := Except.ok.inj (q.strsz.symm.trans r.sizeRead)
  have refs := Except.ok.inj (q.reference.symm.trans r.linked)
  exact publishPrepared o text linux force owner owned q h d rt rs refs reads
end PrefixFamily
#print axioms PrefixFamily.published_at
