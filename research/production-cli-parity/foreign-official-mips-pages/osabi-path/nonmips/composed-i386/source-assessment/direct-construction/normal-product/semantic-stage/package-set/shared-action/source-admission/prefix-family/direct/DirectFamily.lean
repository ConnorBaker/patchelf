import ScheduledRows
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion PoolAppend
namespace PrefixFamily
def numbered (o : Source src raw) (owner : Words) (tab sz tag : Nat) : Model :=
  ⟨src,owner++o.dynamicWords tab sz o.ids.size tag++o.words 4096,o.cut,4096,o.move,o.v.format⟩

def numericRows (o : Source src raw) (tab sz tag : Nat) :=
  ((valueAt (valueAt o.numeric tab o.move.addr) sz o.move.payload.size).push (tag,o.pool.file.len))

structure LayoutReads (o : Source src raw) (owner : Words) (tab sz tag : Nat)
    (refs : StringRefs) where
  rights : ReadRights (numbered o owner tab sz tag) (numericRows o tab sz tag) o.v src
  names : refStrings (o.pool.file.bytes src) o.numeric stringRefTag=.ok refs
  keys : stringRefTag tag=true ∧ (o.numeric[tab]?).all (fun row => !stringRefTag row.1)=true ∧
    (o.numeric[sz]?).all (fun row => !stringRefTag row.1)=true

/-- Independent source permissions for allocation and original coordinate reads, followed by
    source-projected Ehdr/PHT/SHT, DYNAMIC, linked strings, REL/PLT and segment windows. -/
theorem direct_at (o : Source src old) (i : Interval o limit) (r : Original o limit)
    (cells : Cells o limit r.tab r.sz o.ids.size) (text : ByteArray)
    (bound : text.size≤limit) (nz : text.isEmpty=false) (mode : tag=15 ∨ tag=29)
    (virt : o.virtualEnd=134513976) (cut : o.cut=1336) (poolLen : o.pool.file.len=74)
    (align : o.v.format.field src o.v.format.program (o.v.phBase o.load) .alignment=4096)
    (other : ∀ k<o.v.segments.size, k≠o.load → let p := o.v.format.field src o.v.format.program (o.v.phBase k)
      p .kind=1 → p .address=134518072 ∧ p .memorySize=292 ∧ p .alignment=4096)
    (limitBound : limit≤2685) (owner : Words) (owned : SymbolOwners.selections o.v src #[o.move]=.ok owner)
    (resources : LayoutReads (atText o text) owner r.tab r.sz tag r.refs) :
    ∃ plan, Direct.prepare src text tag 4096=.ok plan := by
  let t := atText o text
  obtain ⟨q,h,d⟩ := prepare_at o i r cells text bound nz mode virt cut poolLen align other limitBound
  have rt : q.tab=r.tab := Except.ok.inj (q.strtab.symm.trans r.tabRead)
  have rs : q.sizeRow=r.sz := Except.ok.inj (q.strsz.symm.trans r.sizeRead)
  have names : q.refs=r.refs := Except.ok.inj (q.reference.symm.trans r.linked)
  obtain ⟨xs,read,w⟩ := scheduled h
  have own := (owners o text).trans owned
  have ex := Except.ok.inj (read.symm.trans own); subst xs
  have model : q.stage.model t=numbered t owner r.tab r.sz tag := by
    unfold Stage.model numbered
    rw [w,d,rt,rs]
  have rows : q.rows t=numericRows t r.tab r.sz tag := by unfold Prepared.rows numericRows; rw [rt,rs]
  apply direct_after_prepare t q (reelect o text) h
  · rw [model,rows]; exact resources.rights
  · rw [names]; exact resources.names
  · rw [rt,rs]; exact resources.keys
/-- The same prepared bytes are published by the actual pure constructor and carry its effect. -/
theorem constructs {text : ByteArray} (h : ∃ plan, Direct.prepare src text tag page=.ok plan) :
    ∃ out, Direct.construct src text tag page=.ok out ∧ Direct.Effect src text tag out.val := by
  obtain ⟨plan,read⟩ := h
  exact ⟨_,Direct.construct_of_prepare plan read,plan.effect⟩
end PrefixFamily
#print axioms PrefixFamily.direct_at
