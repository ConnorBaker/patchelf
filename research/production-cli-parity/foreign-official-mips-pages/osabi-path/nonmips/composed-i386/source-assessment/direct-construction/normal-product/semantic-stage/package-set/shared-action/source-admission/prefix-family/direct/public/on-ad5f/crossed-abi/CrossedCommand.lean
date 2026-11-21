import PublicSites
import DirectFamily
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open I386Construction
namespace PrefixFamily
structure HeaderOrigin (src : ByteArray) (v : View) (code : UInt8) : Prop where
  view : ClassView.view src=.ok v
  arch : src[4]?=some 1 ∧ src[5]?=some 1 ∧ (Format.mk false (src[5]?==some 2)).field src
    (Format.mk false (src[5]?==some 2)).header 0 .machine=3
  different : (code==src[7]!)=false
  permit : (!v.pht.overlaps ⟨7,1⟩ && !v.sht.overlaps ⟨7,1⟩ && v.exclusive ⟨7,1⟩)=true

private theorem changedHeader (r : HeaderOrigin src v code) :
    ∃ h,header src code=.ok h ∧ h.original=v ∧ h.staged=src.set! 7 code := by
  obtain ⟨read,⟨elf,le,mach⟩,ne,rights⟩ := r
  unfold header
  have hn : ¬((code==src[7]!)=true) := by simp [ne]
  simp only [read_ok read,granted (And.intro elf (And.intro le mach)),dif_neg hn,granted rights,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl,rfl,rfl⟩

structure CrossReads (input : ByteArray) (before : View) (o : Source staged raw) (owner : Words)
    (tab sz tag : Nat) (refs : StringRefs) (code : UInt8) where
  layout : LayoutReads o owner tab sz tag refs
  oldSegments : ∀ i : Fin before.segments.size, finishKind before.segments[i]=true →
    ready (numbered o owner tab sz tag) input before.segments[i] ((numbered o owner tab sz tag).v.segments[i.val]?)
  extra : More (numbered o owner tab sz tag) (numericRows o tab sz tag) before input raw code
    (ReadRights.mk layout.rights.toReadSites oldSegments)
  names : Nine o tab sz tag
  originalNames : before.stringRoles input pathStringTag=.ok [names.refs,names.refs,names.refs]
  relocations : ∃ vals, relocationViews input View.i386ProgramRoles sample=.ok vals ∧ relocationViews staged View.i386ProgramRoles sample=.ok vals

theorem crossedPrepared (before : View) (linux force : Bool) (text : String)
    (origin : HeaderOrigin input before (if linux then 3 else 0))
    (o : Source (input.set! 7 (if linux then 3 else 0)) old) (owner : Words)
    (owned : SymbolOwners.selections o.v (input.set! 7 (if linux then 3 else 0)) #[o.move]=.ok owner)
    (q : Prepared (atText o text.toUTF8) (if force then 15 else 29) 4096)
    (h : (atText o text.toUTF8).prepare (if force then 15 else 29) 4096=.ok q)
    (d : q.stage.delta=4096) (rt : q.tab=tab) (rs : q.sizeRow=sz) (refEq : q.refs=refs)
    (r : CrossReads input before (atText o text.toUTF8) owner tab sz (if force then 15 else 29) refs (if linux then 3 else 0)) :
    ∃ out, mainCommand input text linux force=.ok out ∧ Published input out.val text linux force := by
  let raw := text.toUTF8
  let tag := if force then 15 else 29
  let t := atText o raw
  let code : UInt8 := if linux then 3 else 0
  obtain ⟨xs,found,w⟩ := scheduled h
  have ow := Except.ok.inj (found.symm.trans ((owners o raw).trans owned)); subst xs
  have model : q.stage.model t=numbered t owner tab sz tag := by unfold Stage.model numbered; rw [w,d,rt,rs]
  have rows : q.rows t=numericRows t tab sz tag := by unfold Prepared.rows numericRows; rw [rt,rs]
  have resources : ∃ (rd : ReadRights (q.stage.model t) (q.rows t) t.v (input.set! 7 code)) (seg : ∀ i : Fin before.segments.size, finishKind before.segments[i]=true → ready (q.stage.model t) input before.segments[i] ((q.stage.model t).v.segments[i.val]?)),
    Nonempty (More _ _ before input raw code (ReadRights.mk rd.toReadSites seg)) := by
    rw [model,rows]; exact ⟨r.layout.rights,r.oldSegments,⟨r.extra⟩⟩
  obtain ⟨rd,seg,⟨extra⟩⟩ := resources
  have named : ∃ n : Nine t q.tab q.sizeRow tag, before.stringRoles input pathStringTag=.ok [n.refs,n.refs,n.refs] := by
    rw [rt,rs]; exact ⟨r.names,r.originalNames⟩
  obtain ⟨n,no⟩ := named
  obtain ⟨out,ok⟩ := constructedFrom t q (reelect o raw) h rd before origin.view seg (by rw [refEq]; exact r.layout.names)
    (by rw [rt,rs]; exact r.layout.keys) n no (Or.inr r.relocations) extra
  obtain ⟨header',hh,v,staged⟩ := changedHeader origin
  have qual : ∃ z,qualified input raw force code=.ok z := by
    change header input code=.ok header' at hh
    unfold qualified; rw [hh]
    simp only [bind,Except.bind]
    unfold qualifiedAt
    cases header' with | mk bv st seen stage cl le machine =>
      dsimp only at v staged
      subst bv; subst st
      dsimp only
      erw [ok]
      exact ⟨_,rfl⟩
  obtain ⟨z,admitted⟩ := qual
  have yes : ∃ out,mainCommand input text linux force=.ok out := by
    unfold mainCommand; rw [preferredChoice admitted]; exact ⟨_,rfl⟩
  obtain ⟨out,hit⟩ := yes; exact ⟨out,hit,out.property⟩
theorem crossed_at (linux force : Bool) (before : View) (origin : HeaderOrigin input before (if linux then 3 else 0))
    (o : Source (input.set! 7 (if linux then 3 else 0)) old) (i : Interval o limit) (r : Original o limit)
    (cells : Cells o limit r.tab r.sz o.ids.size) (text : String)
    (bound : text.toUTF8.size≤limit) (nz : text.toUTF8.isEmpty=false)
    (virt : o.virtualEnd=134513976) (cut : o.cut=1336) (poolLen : o.pool.file.len=74)
    (align : o.v.format.field (input.set! 7 (if linux then 3 else 0)) o.v.format.program (o.v.phBase o.load) .alignment=4096)
    (other : ∀ k<o.v.segments.size, k≠o.load → let p := o.v.format.field (input.set! 7 (if linux then 3 else 0)) o.v.format.program (o.v.phBase k)
      p .kind=1 → p .address=134518072 ∧ p .memorySize=292 ∧ p .alignment=4096)
    (limitBound : limit≤2685) (owner : Words) (owned : SymbolOwners.selections o.v (input.set! 7 (if linux then 3 else 0)) #[o.move]=.ok owner)
    (reads : CrossReads input before (atText o text.toUTF8) owner r.tab r.sz (if force then 15 else 29) r.refs (if linux then 3 else 0)) :
    ∃ out, mainCommand input text linux force=.ok out ∧ Published input out.val text linux force := by
  let t := atText o text.toUTF8
  let tag := if force then 15 else 29
  let code : UInt8 := if linux then 3 else 0
  have mode : tag=15 ∨ tag=29 := by cases force <;> decide
  obtain ⟨q,h,d⟩ := prepare_at o i r cells text.toUTF8 bound nz mode virt cut poolLen align other limitBound
  have rt := Except.ok.inj (q.strtab.symm.trans r.tabRead)
  have rs := Except.ok.inj (q.strsz.symm.trans r.sizeRead)
  have refs := Except.ok.inj (q.reference.symm.trans r.linked)
  exact crossedPrepared before linux force text origin o owner owned q h d rt rs refs reads
end PrefixFamily
#print axioms PrefixFamily.crossed_at
