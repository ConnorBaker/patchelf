import ModeSymbols
import ModeChain
import RoleOriginal
open Patchelf Elf ClassView StoredNeeded Fields Fields.VersionGrowth ModeSource MappedRequirements
set_option smartUnfolding false
namespace ModeVersions
private theorem names_eq (rs : Array (Nat×ByteArray)) (txt : ByteArray) (mode : tag=15 ∨ tag=29) :
    (retagText tag txt rs).filter (fun (k,_) => !pathTag k)=rs.filter (fun (k,_) => !pathTag k) := by
  let put := fun (r : Nat×ByteArray) => if pathTag r.1 then (tag,txt) else r
  let keep := fun (r : Nat×ByteArray) => !pathTag r.1
  change (rs.map put).filter keep=_
  rw [Array.filter_map]
  have pred : keep ∘ put=keep := by
    funext r
    by_cases p : pathTag r.1=true
    · have yes : pathTag tag=true := by rcases mode with rfl|rfl <;> rfl
      simp [keep,put,p,yes]
    · simp [keep,put,p]
  rw [pred]
  refine (Array.map_congr_left (g := id) ?_).trans (Array.map_id _)
  intro x hx; have h := (Array.mem_filter.mp hx).2
  simp only [keep,Bool.not_eq_true'] at h
  simp [put,h]

def role (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s)
    (r : ModeVirtual.Role s layers root) (mode : tag=15 ∨ tag=29) :
    Except String {pair : Role × Role // readRole s.v src layers root=.ok pair.1 ∧
      readRole s.v (emit src s.ws) layers root=.ok pair.2 ∧ roleKey pair.1=roleKey pair.2} := do
  let rows := r.oldRows
  let pool := r.pool.bytes src
  if defs : rows.filter (·.1 == 0x6ffffffc)=#[] then
    let ⟨base,rootEq⟩ ← readOk (dynamicValue rows 0x6ffffffe "GNU requirement root" "missing VERNEED")
    if demand : rows.filter (·.1==0x6ffffffe)=#[(0x6ffffffe,base)] then
      let ⟨entries,oldEntries,newEntries⟩ ← chain s.v src s.ws layers ⟨pool⟩ base
      let ⟨sym,oldSym,newSym⟩ ← symbolPair s cap r mode
      let ⟨refs,oldRefs⟩ ← readOk (refStrings pool rows)
      have newRefs : refStrings pool r.rows=.ok (retagText tag text refs) := by
        obtain ⟨x,old,new_⟩ := r.references
        cases Except.ok.inj (oldRefs.symm.trans old)
        exact new_
      let a : Role := ⟨root,(r.addr,rows),(r.poolAddr,pool),refs,entries,sym,[]⟩
      let b : Role := ⟨root,(r.addr,r.rows),(r.poolAddr,pool),retagText tag text refs,entries,sym,[]⟩
      have dl : MappedDefinitions.atRows s.v src layers rows pool=.ok [] := by unfold MappedDefinitions.atRows; rw [defs]; rfl
      have dr : MappedDefinitions.atRows s.v (emit src s.ws) layers r.rows pool=.ok [] := by
        unfold MappedDefinitions.atRows; rw [r.shape,selected _ mode (by decide : pathTag 0x6ffffffc=false),defs];rfl
      have left : atRows s.v src layers rows pool=.ok entries := by unfold atRows; rw [demand]; exact oldEntries
      have right : atRows s.v (emit src s.ws) layers r.rows pool=.ok entries := by
        unfold atRows; rw [r.shape,selected _ mode (by decide : pathTag 0x6ffffffe=false),demand]; exact newEntries
      have originalSym : MappedVersym.observeRows s.v src layers r.addr rows pool=.ok sym := oldSym
      have freshSym : MappedVersym.observeRows s.v (emit src s.ws) layers r.addr r.rows pool=.ok sym := newSym
      have first : s.v.mappedDynamic src layers root=.ok (r.addr,rows) := r.originalDynamic
      have second : s.v.mappedPool src layers rows=.ok (r.poolAddr,pool) := r.originalPool
      have stored : s.v.mappedPool (emit src s.ws) layers r.rows=.ok (r.poolAddr,pool) := r.strings
      return ⟨(a,b),by
        simp only [readRole,first,second,oldRefs,originalSym,dl,left,a,bind,Except.bind,pure,Except.pure],by
        simp only [readRole,r.dynamic,stored,newRefs,freshSym,dr,right,b,bind,Except.bind,pure,Except.pure],by
        change (_,_,_,_,_) = (_,_,_,_,_)
        simp only [a,b,Prod.mk.injEq,true_and]
        exact ⟨(names_eq refs text mode).symm,by rw [r.shape,any_tag _ mode (by decide : pathTag 0x6ffffffc=false)]⟩⟩
    throw "source needs one mapped version requirement root"
  throw "unsupported mapped version definition root"
end ModeVersions
