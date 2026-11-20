import ClassDecline
import EarlyDefault
import SameSlotSource
import PathAfterDrop
open Patchelf Patchelf.Elf ClassView Patchelf.CLI StoredNeeded
open ResolutionCache.Phases OriginalComparison
namespace OrdinaryFitting

def block (c : Conversion b text) : Except String (RowsBlock c) := do
  let field := c.v.format.field b c.v.format.dynamic (c.dyn.file.pos+c.i*c.v.format.dynamic.size)
  let ⟨roles,seen⟩ ← marked (c.v.stringRoles b)
  match gate : rowGate b c.v c.ds c.active with
  | .ok _ => throw "active version gate did not decline"
  | .error why =>
    if h : (c.old == text)=false ∧ field .tag=29 ∧ (c.v.section b ".note.nixos.ldcache").isOk=false ∧
        c.dyn.link=c.ds ∧ (c.ds != c.v.names)=true ∧ c.v.backing b c.pool.addr c.pool.file.len=.ok c.pool.file ∧
        roles.all (· == c.refs)=true ∧ 0 < field .value ∧ text.size ≤ c.old.size ∧
        c.v.sections.any (·.kind == 0x6ffffffd)=false then
      let ⟨old,mode,note,owner,other,backing,agree,pos,fit,defs⟩ := h
      return ⟨roles,old,mode,note,owner,other,backing,seen,agree,pos,fit,defs,why,gate⟩
    else throw "source lacks original class-slot prefix"

def classDeclines (b text : ByteArray) (page : Nat) :
    Except String (PLift (∀ keep, (setClassPath b text false none page keep).toOption=none)) := do
  let some c := conversion b text | throw "missing nominal path and string owners"
  let u ← block c
  let ⟨(r,trace),readable⟩ ← marked (StoredRunpath.read b)
  match cap : StoredRunpath.capacityPlan b with
  | .ok _ => throw "linked table has additional capacity"
  | .error why =>
    if h : r.rows.any (fun row => row.1==15 || row.1==29)=true ∧
        StoredRunpath.samePath b text=false ∧ appendedPath c.refs 29 text=false then
      return ⟨by
        intro keep
        have first := populated c.v r readable h.1 (text:=text) cap
        simp [setClassPath,c.header,first,h.2.1,c.refsRead,c.present,u.slot page,h.2.2,
          bind,Except.bind,Pure.pure,Except.pure]
        rfl⟩
    else throw "expected populated changed path in original class view"

/-- Under the acquired original resources, the actual cache-framed dispatcher reaches
the same-tag row writer and emits the original plan's words. -/
def cachedSame (s : Source opts st.bytes text st.parsed.elf) (mode : opts.forceRpath=false) :
    Except String (PLift (flagPathResult opts st text=.ok (.bytes (emit st.bytes s.words)))) := do
  let p ← sameSlot s
  let ⟨blocked⟩ ← classDeclines st.bytes text (opts.pageSize.getD 4096)
  have early (fr : NoteFrame) : cacheFreePath? opts st.bytes text st.retained.isSome fr=none := by
    simp [cacheFreePath?,mode,blocked]
  return ⟨by
    have tag := p.mode
    rw [mode] at tag
    cases note : st.notes <;>
      simpa [flagPathResult,note,early,p.single,mode,tag] using p.rowResult⟩

end OrdinaryFitting
#print axioms OrdinaryFitting.cachedSame
