import Patchelf.Elf.NeededReplacement
import NoDefinitions
import ProjectedGroup
import ProjectedSymbols
import EmptySymbol
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.NeededReplacement
namespace VersionWord.Joint
open NeededRoleRows
local instance : ReflBEq ByteArray where
  rfl := by intro b; cases b with | mk xs => exact beq_self_eq_true xs

def checkedRole (m : MappedResult v src ws ls o) := do
  let g ← projectGroup v src ls o m.rows m.pool ws
  let t ← if m.rows.any (·.1 == 0x6ffffff0) then do
    let v ← MappedVersym.projectSymbol v src ls o m.root m.rows m.pool ws
    let reads := v.reads m.dynamic ⟨_,m.poolRead⟩
    pure (⟨some v.symbol,v.group,reads.1,reads.2⟩ : RoleSymbol _ _ _ _ _)
  else emptySymbol m
  return (g,t)
private def binds (f : Format) (r : Array (Nat × Nat)) (es : List MappedRequirements.Entry)
    (t : Option MappedVersym.Table) := t.map (VersionReference.meaning f
  (es.map fun e => (e.provider,e.requirement.2)) [] (!(r.any (·.1 == 0x6ffffffc))))

structure Observations (src : ByteArray) (ws : Words) (pairs : List Names) : Type where
  names : checkForeignNames src (emit src ws) pairs = .ok ()
  versions : MappedRequirements.check src (emit src ws) pairs = .ok ()
  operands : retainRuntimeRelocations src (emit src ws) = .ok ()

structure VersionAfter (src : ByteArray) (ws : Words) (pairs : List Names) : Type where
  definitions : StableDefinitions src (emit src ws)
  check : MappedRequirements.check src (emit src ws) pairs = .ok ()
  retained : retainRuntimeRelocations src (emit src ws) = .ok ()

def versionAfter (src : ByteArray) (ws : Words) (pairs : List Names) (v₀ : View)
    (source : view src = .ok v₀) (target : view (emit src ws) = .ok v₀)
    (pages : v₀.i386Pages (emit src ws) = some ls)
    (origins : v₀.i386ProgramRoles (emit src ws) ls = .ok [p,q])
    (m : MappedResult v₀ src ws ls p) (n : MappedResult v₀ src ws ls q) :
    Except String (VersionAfter src ws pairs) := do
  let defs ← definitionEmpty src ws v₀ source target pages origins m n
  let (a,u) ← checkedRole m
  let (b,v) ← checkedRole n
  let ⟨needs,nr⟩ ← record (MappedRequirements.roles v₀ src)
  let ⟨syms,sr⟩ ← record (MappedVersym.lookupRoles v₀ src)
  let ⟨oldBindings,obr⟩ ← record (MappedRequirements.bindings v₀ src (syms.map Prod.snd) needs pairs)
  let ⟨(sf,orig),orr⟩ ← record (relocationViews src View.i386ProgramRoles Operands.observe)
  let next := [u.group,v.group]
  let projected := [binds v₀.format m.rows a.entries u.symbol,
    binds v₀.format n.rows b.entries v.symbol]
  let wanted := [MappedVersym.Lookup.empty,MappedVersym.Lookup.empty]
  let ⟨lookup⟩ ← needProof ((syms.map Prod.fst == wanted) = true) "source lookup route is not empty"
  if h : v₀.linuxI386 src = true ∧ (oldBindings == projected) = true ∧
      (MappedRequirements.meaning needs pairs == MappedRequirements.meaning [a.entries,b.entries] []) = true ∧
      (sf == v₀.format && Operands.tables orig == Operands.tables next) = true ∧ Operands.aligned orig next = true then
    have lr := a.read ⟨_,m.read⟩
    have rr := b.read ⟨_,n.read⟩
    let dst := emit src ws
    have ver : MappedVersym.lookupRoles v₀ dst = .ok [(.empty,u.symbol),(.empty,v.symbol)] := by
      simp [MappedVersym.lookupRoles,dst,pages,origins,List.mapM_cons,u.symbolRead,v.symbolRead,Bind.bind,Except.bind,pure,Except.pure]
    have req : MappedRequirements.roles v₀ dst = .ok [a.entries,b.entries] := by
      simp [MappedRequirements.roles,dst,pages,origins,List.mapM_cons,lr,rr,Bind.bind,Except.bind,pure,Except.pure]
    have br : MappedRequirements.bindings v₀ dst [u.symbol,v.symbol] [a.entries,b.entries] [] = .ok projected := by
      simp [MappedRequirements.bindings,dst,pages,origins,m.dynamic,n.dynamic,
        projected,binds,List.mapM_cons,need,Bind.bind,Except.bind,pure,Except.pure]
    have checked : MappedRequirements.check src dst pairs = .ok () := by
      simp [MappedRequirements.check,source,target,dst,defs.check,nr,sr,ver,req,obr,br,
        show (syms.map Prod.fst == [MappedVersym.Lookup.empty,.empty]) = true from lookup,h.2.1,h.2.2.1,need,Bind.bind,Except.bind,pure,Except.pure]
    return ⟨defs,checked,Operands.retain orr (relocation_roles target pages origins u.relocRead v.relocRead) h.2.2.2.1 h.2.2.2.2⟩
  throw "projected version references, requirements or relocation operands differ"

def observeWords (src : ByteArray) (ws : Words) (pairs : List Names) :
    Except String (Observations src ws pairs) := do
  let c ← captureChange src ws pairs
  let versions ← versionAfter src ws pairs c.v c.oldView c.newView c.newWorld c.newElection c.mainRole c.openedRole
  if i386 : c.v.linuxI386 src = true then
    let dst := emit src ws
    have renamed : (c.refs.map (NeededRoleRows.replace pairs) == c.refs.map (NeededRoleRows.replace pairs)) = true :=
      beq_self_eq_true _
    have names : checkForeignNames src dst pairs = .ok () := by
      simp only [checkForeignNames,c.oldView,i386,c.before,dst,c.newView,c.after,Bind.bind,Except.bind,↓reduceIte]
      change (do unless (c.refs.map (NeededRoleRows.replace pairs) == c.refs.map (NeededRoleRows.replace pairs)) do
                    throw "mapped dependency names differ after replacement"
                 MappedRequirements.check src (emit src ws) pairs) = _
      simpa [renamed,Bind.bind,Except.bind,pure,Except.pure] using versions.check
    return ⟨names,versions.check,versions.retained⟩
  throw "replacement requires i386"
end VersionWord.Joint
