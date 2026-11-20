import RehomeSymbolSelection
import SymbolChoiceStages
import QualifyInsertion
namespace ElfDenotation.RehomeChoice
open Growth LocalRoles RoleCore NameOnly.RuntimeCore DirectBoundary GapInsertion TypedGapInsertion

/-- The old realization's selected watch and its independently useful source placement. -/
structure Qualification (src : Buffer) (text : Text) where
  watch : InsertionContext.Watch
  condition : ∃ before rx rw relro dyn ri wi li di sym got ss ps,
    ∃ h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true,
      UsefulInsertion (sourcePlacement_iff.mp h) watch

private def uniqueProgram (ps : List Program) (p : Program → Bool) (label : String) :=
  match ps.zipIdx.filter (fun (row,_) => p row) with
  | [x] => Except.ok x
  | _ => .error label

def qualify (src : Buffer) (text : Text) : Except String (Qualification src text) := do
  let b ← readBoundary src
  let ps := b.image.programs
  let (rx,ri) ← uniqueProgram ps (fun p => p.kind.val == 1 && p.flags.val == 5) "RX selection"
  let (rw,wi) ← uniqueProgram ps (fun p => p.kind.val == 1 && p.flags.val == 6) "RW selection"
  let (relro,li) ← uniqueProgram ps (fun p => p.kind.val == 0x6474e552) "RELRO selection"
  let (dyn,di) ← uniqueProgram ps (fun p => p.kind.val == 2) "DYNAMIC selection"
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites src b
  let poolSite ← PathWindowEdit.poolSectionSite src b
  if h : sourcePlacement? true src b .runpath text rx rw relro dyn ri wi li di sym got ss poolSite = true then
    let u ← qualifyUseful h
    return ⟨u.1,b,rx,rw,relro,dyn,ri,wi,li,di,sym,got,ss,poolSite,h,u.2.down⟩
  else throw "source placement"

inductive Policy (src dst : Buffer) (text : Text) where
  | pool (policy : RunpathChoice.Policy)
  | rehome (q : Qualification src text)
      (checked : ∃ (b : Boundary src) (a : Boundary dst),
        readBoundary src = .ok b ∧ readBoundary dst = .ok a ∧
        CheckedGapInsertion.Effect b a (some (.runpath,text)) q.watch)
structure Result (src : Buffer) (text : Text) where
  target : Buffer
  policy : Policy src target text
  effect : SymbolRunpathChoice.Effect src target text

/-- Total when given the independently established source resource. -/
def fromQualified (q : Qualification src text) : Result src text :=
  match actual : TypedGapInsertion.realize src (some (.runpath,text)) with
  | .error _ => False.elim (by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,u⟩ := q.condition
      obtain ⟨_,ok,_⟩ := RehomeReferences.useful_compact h u
      rw [ok] at actual
      contradiction)
  | .ok result => ⟨result.val,.rehome q (by
      obtain ⟨b,a,w,read,elected,after,effect⟩ := result.property
      obtain ⟨old,_,_,_,_,_,_,_,_,_,_,_,_,_,u⟩ := q.condition
      have eq := Except.ok.inj (old.readback.symm.trans read)
      cases eq
      exact ⟨b,a,read,after,(Except.ok.inj (elected.symm.trans u.elected)) ▸ effect⟩),by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,u⟩ := q.condition
      obtain ⟨r,ok,⟨retained,old,new⟩,names,oldNames,newNames⟩ := RehomeReferences.useful_compact h u
      cases Except.ok.inj (ok.symm.trans actual)
      exact ⟨retained,names,by simp [SymbolRunpathChoice.observe,old,oldNames,Bind.bind,Except.bind,Pure.pure,Except.pure],
        by simp [SymbolRunpathChoice.observe,new,newNames,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩⟩

/-- Keep the cheaper in-place policies first. Only rehome elects the legacy watch. -/
def setWith (src : Buffer) (text : Text) (fallback : Unit → Except String (Qualification src text)) :
    Except String (Result src text) :=
  match SymbolRunpathChoice.set src text with
  | .ok x => .ok ⟨x.target,.pool x.policy,x.effect⟩
  | .error _ => (fallback ()).map fromQualified

def set (src : Buffer) (text : Text) := setWith src text (fun _ => qualify src text)

/-- Caller witnesses suffice even if automatic source discovery is unavailable. -/
theorem setWith_qualified (q : Qualification src text) :
    ∃ result, setWith src text (fun _ => .ok q) = .ok result := by
  cases h : SymbolRunpathChoice.set src text with
  | ok x => exact ⟨⟨x.target,.pool x.policy,x.effect⟩,by simp [setWith,h]⟩
  | error e => exact ⟨fromQualified q,by simp [setWith,h,Except.map]⟩

theorem admitted (h : SymbolRunpathChoice.Useful src text ∨ ∃ q, qualify src text = .ok q) :
    (set src text).isOk := by
  cases x : SymbolRunpathChoice.set src text with
  | ok r => simp [set,setWith,x,Except.isOk,Except.toBool]
  | error err =>
    obtain h|⟨q,qualified⟩ := h
    · have good := SymbolRunpathChoice.accepts_iff.mpr h
      simp [x,Except.isOk,Except.toBool] at good
    · simp [set,setWith,x,qualified,Except.map,Except.isOk,Except.toBool]
end ElfDenotation.RehomeChoice
