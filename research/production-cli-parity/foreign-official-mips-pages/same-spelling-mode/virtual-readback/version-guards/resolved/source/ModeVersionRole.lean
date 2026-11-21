import ModeSymbols
import ModeChain

open Patchelf Elf ClassView StoredNeeded Fields Fields.VersionGrowth ModeSource MappedRequirements
set_option smartUnfolding false
namespace ModeVersions
def readOk (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .error e => throw e | .ok v => return ⟨v,rfl⟩

def reqSlots (es : List Entry) := es.map fun e => (e.provider,e.requirement.2)
def roleKey (f : Format) (r : Role) := (r.strings.filter (fun (k,_) => !pathTag k),
  r.requirements.map (fun e => (StoredNeeded.rename [] e.provider,e.requirement)),r.definitions,r.symbols.exports,
  versionUses f (reqSlots r.requirements) (!(r.dynamic.2.any (·.1==0x6ffffffc))) r.symbols)

theorem group_eq {as bs : List Role} (f : Format) (h : as.map (roleKey f)=bs.map (roleKey f)) :
    (as.map (fun r => r.strings.filter (fun (k,_) => !pathTag k)), rolesMeaning f as [])=
    (bs.map (fun r => r.strings.filter (fun (k,_) => !pathTag k)), rolesMeaning f bs []) := by
  simp only [rolesMeaning,meaning,MappedDefinitions.meaning,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa [List.map_map,Function.comp_def,roleKey] using congrArg (List.map Prod.fst) h
    | simpa [List.map_map,Function.comp_def,roleKey] using congrArg (List.map (fun p => p.2.1)) h
    | simpa [List.map_map,Function.comp_def,roleKey] using congrArg (List.map (fun p => p.2.2.1.map MappedDefinitions.Entry.meaning)) h
    | simpa [List.map_map,Function.comp_def,roleKey] using congrArg (List.map (fun p => p.2.2.2.1)) h
    | simpa [List.map_map,Function.comp_def,roleKey,versionUses,reqSlots] using congrArg (List.map (fun p => p.2.2.2.2)) h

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
      readRole s.v (emit src s.ws) layers root=.ok pair.2 ∧ roleKey s.v.format pair.1=roleKey s.v.format pair.2} := do
  let rows := r.oldRows
  let pool := r.pool.bytes src
  if defs : rows.filter (·.1 == 0x6ffffffc)=#[] then
    let ⟨base,rootEq⟩ ← readOk (dynamicValue rows 0x6ffffffe "GNU requirement root" "missing VERNEED")
    if demand : rows.filter (·.1==0x6ffffffe)=#[(0x6ffffffe,base)] then
      let ⟨entries,oldEntries,newEntries⟩ ← chain s.v src s.ws layers ⟨pool⟩ base
      let ⟨(oldSymbol,newSymbol),oldSym,newSym,exports,uses⟩ ← symbolPair s cap r mode (reqSlots entries) (!(rows.any (·.1==0x6ffffffc)))
      let ⟨refs,oldRefs⟩ ← readOk (refStrings pool rows)
      have newRefs : refStrings pool r.rows=.ok (retagText tag text refs) := by
        obtain ⟨x,old,new_⟩ := r.references
        cases Except.ok.inj (oldRefs.symm.trans old)
        exact new_
      let a : Role := ⟨root,(r.addr,rows),(r.poolAddr,pool),refs,entries,oldSymbol,[]⟩
      let b : Role := ⟨root,(r.addr,r.rows),(r.poolAddr,pool),retagText tag text refs,entries,newSymbol,[]⟩
      have dl : MappedDefinitions.atRows s.v src layers rows pool=.ok [] := by unfold MappedDefinitions.atRows; rw [defs]; rfl
      have dr : MappedDefinitions.atRows s.v (emit src s.ws) layers r.rows pool=.ok [] := by
        unfold MappedDefinitions.atRows; rw [r.shape,selected _ mode (by decide : pathTag 0x6ffffffc=false),defs];rfl
      have left : atRows s.v src layers rows pool=.ok entries := by unfold atRows; rw [demand]; exact oldEntries
      have right : atRows s.v (emit src s.ws) layers r.rows pool=.ok entries := by
        unfold atRows; rw [r.shape,selected _ mode (by decide : pathTag 0x6ffffffe=false),demand]; exact newEntries
      have originalSym : MappedVersym.observeRows s.v src layers r.addr rows pool=.ok oldSymbol := oldSym
      have freshSym : MappedVersym.observeRows s.v (emit src s.ws) layers r.addr r.rows pool=.ok newSymbol := newSym
      have first : s.v.mappedDynamic src layers root=.ok (r.addr,rows) := r.originalDynamic
      have second : s.v.mappedPool src layers rows=.ok (r.poolAddr,pool) := r.originalPool
      have stored : s.v.mappedPool (emit src s.ws) layers r.rows=.ok (r.poolAddr,pool) := r.strings
      return ⟨(a,b),by
        simp only [readRole,first,second,oldRefs,originalSym,dl,left,a,bind,Except.bind,pure,Except.pure],by
        simp only [readRole,r.dynamic,stored,newRefs,freshSym,dr,right,b,bind,Except.bind,pure,Except.pure],by
        have tagRetained := any_tag r.oldRows mode (by decide : pathTag 0x6ffffffc=false)
        simp only [roleKey,a,b,Prod.mk.injEq,true_and]
        exact ⟨(names_eq refs text mode).symm,exports,by simpa only [r.shape,tagRetained] using uses⟩⟩
    throw "source needs one mapped version requirement root"
  throw "unsupported mapped version definition root"
end ModeVersions
