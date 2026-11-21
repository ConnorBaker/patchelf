import HeaderEnroll
import VirtualRole
import OriginalTables
open Patchelf Elf ClassView StoredNeeded
namespace ModeVirtual
private instance : DecidableEq Span := fun a b =>
  decidable_of_iff (a.pos=b.pos ∧ a.len=b.len) (by cases a; cases b; simp [Span.mk.injEq])
private def mark (a : Except String α) : Except String {x // a=.ok x} :=
  match a with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e

structure Role (s : ModeWitness.Source src text tag) (layers : List LoadPages) (phtOrigin : Nat) where
  addr : Nat
  rows : Array (Nat×Nat)
  poolAddr : Nat
  pool : Span
  dynamic : s.v.mappedDynamic (emit src s.ws) layers phtOrigin=.ok (addr,rows)
  oldRows : Array (Nat×Nat)
  shape : rows=oldRows.map (ModeSource.tagOnly tag)
  originalDynamic : s.v.mappedDynamic src layers phtOrigin=.ok (addr,oldRows)
  originalPool : s.v.mappedPool src layers oldRows=.ok (poolAddr,pool.bytes src)
  references : ∃ old, refStrings (pool.bytes src) oldRows=.ok old ∧
    refStrings (pool.bytes src) rows=.ok (ModeSource.retagText tag text old)
  strings : s.v.mappedPool (emit src s.ws) layers rows=.ok (poolAddr,pool.bytes src)

def role (s : ModeWitness.Source src text tag) (layers : List LoadPages) (phtOrigin : Nat) :
    Except String (Role s layers phtOrigin) := do
  let some d := (s.v.dynamicExtents src phtOrigin)[0]? | throw "missing original DYNAMIC"
  if decl : s.v.dynamicExtents src phtOrigin=#[d] then
   let areaLen := d.len/s.v.format.dynamic.size*s.v.format.dynamic.size
   let ⟨area,_⟩ ← mark (s.v.runtimeOrigin (some layers) src d.pos areaLen)
   if width : area.len=areaLen then
    if mapped : pageOrigin layers ⟨d.pos,area.len⟩=some area.pos then
     if inside : area.pos+area.len≤src.size then
      let ⟨(oldBase,oldRows),oldDynamic⟩ ← mark (s.v.mappedDynamic src layers phtOrigin)
      have sameBase : oldBase=d.pos := by
        unfold View.mappedDynamic at oldDynamic
        rw [decl] at oldDynamic
        change (do let rs ← s.v.activeRuntimeRows src d.pos d.len (some layers); pure (d.pos,rs)) = .ok (oldBase,oldRows) at oldDynamic
        cases hr : s.v.activeRuntimeRows src d.pos d.len (some layers) with
        | error e => simp [hr,Functor.map,Except.map] at oldDynamic
        | ok rs =>
          rw [hr] at oldDynamic
          change Except.ok (d.pos,rs)=Except.ok (oldBase,oldRows) at oldDynamic
          exact (congrArg Prod.fst (Except.ok.inj oldDynamic)).symm
      let ⟨(poolAddr,poolBytes),oldPool⟩ ← mark (s.v.mappedPool src layers oldRows)
      let ⟨pool,_⟩ ← mark (s.v.runtimeOrigin (some layers) src poolAddr poolBytes.size)
      if sourcePool : pool.bytes src=poolBytes then
       let indices := List.finRange s.roles.length
       let some i := indices.find? (fun i => s.roles[i].table==area && s.roles[i].pool==pool && s.roles[i].rows==oldRows)
         | throw "original mapped role not in plan"
       if same : s.roles[i].table=area ∧ s.roles[i].pool=pool ∧ s.roles[i].rows=oldRows then
        let planned := oldRows.map (ModeSource.tagOnly tag)
        let ⟨actualAddr,address⟩ ← mark (dynamicValue planned 5 "runtime string-table coordinate" "missing tag")
        let ⟨actualLen,length⟩ ← mark (dynamicValue planned 10 "runtime string-table coordinate" "missing tag")
        if addressEq : actualAddr=poolAddr then
         if lengthEq : actualLen=pool.len then
          if poolMap : pageOrigin layers ⟨poolAddr,pool.len⟩=some pool.pos then
           if poolFit : pool.pos+pool.len≤src.size then
            if poolKeep : Licensed src s.ws [pool] then
             if phtKeep : Licensed src s.ws [⟨phtOrigin,s.v.segments.size*s.v.format.program.size⟩] then
              if phtFit : phtOrigin+s.v.segments.size*s.v.format.program.size≤src.size then
               have rows : s.v.format.rows (emit src s.ws) area=.ok planned := by
                 have h := s.rows i
                 simpa only [same.1,same.2.2] using h
               have refs : ∃ old, refStrings (pool.bytes src) oldRows=.ok old ∧
                   refStrings (pool.bytes src) planned=.ok (ModeSource.retagText tag text old) := by
                 obtain ⟨old,hOld,hNew⟩ := s.decoded i
                 rw [s.rows i] at hNew
                 rw [same.2.1,emit_read poolKeep (List.mem_singleton_self pool),same.2.2] at hNew
                 rw [same.2.1,same.2.2] at hOld
                 exact ⟨old,hOld,hNew⟩
               return ⟨d.pos,planned,poolAddr,pool,
                 mapped_rows src s.ws s.v layers phtOrigin d.pos d.len area planned phtKeep phtFit decl width mapped inside rows,oldRows,rfl,(by simpa only [sameBase] using oldDynamic),
                  (by simpa only [sourcePool] using oldPool),refs,
                 mapped_pool src s.ws s.v layers planned poolAddr pool (address.trans (congrArg Except.ok addressEq)) (length.trans (congrArg Except.ok lengthEq)) poolMap poolFit poolKeep⟩
              throw "original runtime PHT out of file"
             throw "original runtime PHT changed"
            throw "original pool is not licensed"
           throw "original pool out of file"
          throw "original pool mapping differs"
         throw "planned pool size differs"
        throw "planned pool pointer differs"
       throw "original role binding differs"
      throw "original pool observations differ"
     throw "original mapped DYNAMIC out of file"
    throw "original DYNAMIC lacks affine backing"
   throw "original DYNAMIC width differs"
  throw "ambiguous original DYNAMIC"
/-- The fresh virtual string component read by mipsRoles, derived from the
same physical witness and source page image used by the setter. -/
theorem Role.stringsRead {src text : ByteArray} {tag : Nat} {s : ModeWitness.Source src text tag}
    (r : Role s layers phtOrigin) :
    ∃ old, refStrings (r.pool.bytes src) r.oldRows=.ok old ∧
      (do let (_,rows) ← s.v.mappedDynamic (emit src s.ws) layers phtOrigin
          let (_,pool) ← s.v.mappedPool (emit src s.ws) layers rows
          refStrings pool rows) = .ok (ModeSource.retagText tag text old) := by
  obtain ⟨old,seen,want⟩ := r.references
  refine ⟨old,seen,?_⟩
  rw [r.dynamic]
  change (do let (_,pool) ← s.v.mappedPool (emit src s.ws) layers r.rows; refStrings pool r.rows) = _
  rw [r.strings]
  exact want

/-- Both endpoints use the actual mapped readers; source-only acquisition
supplies the old reading and the fresh reading follows from the write frame. -/
theorem Role.forward {src text : ByteArray} {tag : Nat} {s : ModeWitness.Source src text tag}
    (r : Role s layers phtOrigin) :
    ∃ old,
      (do let (_,rows) ← s.v.mappedDynamic src layers phtOrigin
          let (_,pool) ← s.v.mappedPool src layers rows
          refStrings pool rows) = .ok old ∧
      (do let (_,rows) ← s.v.mappedDynamic (emit src s.ws) layers phtOrigin
          let (_,pool) ← s.v.mappedPool (emit src s.ws) layers rows
          refStrings pool rows) = .ok (ModeSource.retagText tag text old) := by
  obtain ⟨old,before,after⟩ := r.stringsRead
  have seen := r.originalDynamic
  refine ⟨old,?_,after⟩
  rw [seen]
  change (do let (_,pool) ← s.v.mappedPool src layers r.oldRows; refStrings pool r.oldRows) = _
  rw [r.originalPool]
  exact before

end ModeVirtual
