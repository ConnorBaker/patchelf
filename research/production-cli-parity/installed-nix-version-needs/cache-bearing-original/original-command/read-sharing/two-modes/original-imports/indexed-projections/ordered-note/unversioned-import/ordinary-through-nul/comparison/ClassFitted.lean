import ClassReads
import FitStages
import PlainStage
import SameSlot
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open Patchelf.Research Soname ResolutionCache.Phases ResolutionCache.Projection CacheFitImage.TwoMode
namespace OrdinaryFitting.SourceClass
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem fittedPlain (st : FittedInput) (simple : st.sharedString = false ∧ st.alternatives = false ∧ st.writable=true)
    (outcome : rewritePathRange src st.window.pos (st.window.pos+st.old.size) text = out)
    (fresh : view out = .ok v) (plain : StringTable.findNullFrom text 0 0 = none)
    (names : v.stringRoles out = .ok (st.roles.map (fun r => r.map fun (k,b) => if pathTag k then (st.tag,text) else (k,b))))
    (defs : st.defs = none) : fittedBody src text page none st = .ok out := by
  obtain ⟨v',dyn,pool,active,i,oldTag,tag,start,old,defs',roles,refs,shared,writable,alt,window⟩ := st
  obtain ⟨rfl,rfl,rfl⟩ := simple
  simp only [fittedBody, Bool.false_eq_true,↓reduceIte,need,pure,Except.pure,
    bind,Except.bind,fittedFinish,requestedCString] at *
  rw [outcome,fresh]
  simp [plain,names,defs]

def selectedBody (p : PlainForce.Plan src text e) (s : FittedInput) (v : View) (page : Nat)
    (lic : Licensed src (p.writes false) []) (fresh : view (emit src (p.writes false)) = .ok v) :
    Except String (PLift (fittedBody src text page none s = .ok (emit src (p.writes false)))) := do
  let ws := p.writes false
  let ⟨raw⟩ ← demand (∀ w∈p.tagWrites false, w.1.pos+w.1.len≤src.size ∧ w.2=w.1.bytes src) "changed ordinary tag"
  let ⟨geom⟩ ← demand (p.lo≤p.hi ∧ p.strings.offset.val+p.hi<src.size ∧ p.row.tag=.runpath ∧
    s.window.pos=p.strings.offset.val+p.lo ∧ s.window.pos+s.old.size=p.strings.offset.val+p.hi)
    "path owner coordinates differ"
  let ⟨shape⟩ ← demand (s.sharedString=false ∧ s.alternatives=false ∧ s.writable=true ∧ s.defs.isNone=true ∧
    (StringTable.findNullFrom text 0 0).isNone=true ∧ v.format.wide=true) "outside ordinary exclusive source"
  let ⟨frames⟩ ← demand (Licensed src ws (MappedElection.support src v)) "changed runtime role geometry"
  let ⟨l,hl⟩ ← linked v src ws lic
  let ⟨r,hr⟩ ← direct v src ws frames lic
  let ⟨requested⟩ ← demand ([l,r] = s.roles.map fun rows => rows.map fun (k,b) =>
    if pathTag k then (s.tag,text) else (k,b)) "source-projected class rows differ"
  have pg : v.i386Pages (emit src ws) = none := by simp [View.i386Pages,View.linuxI386,shape.2.2.2.2.2,guard]
  have names : v.stringRoles (emit src ws)=.ok [l,r] := by simp [View.stringRoles,hl,pg,hr,bind,Except.bind,pure,Except.pure]
  have out := p.asWrites (options "" false false) geom.1 geom.2.1 (fun _ => OriginalComparison.emit_original _ _ raw)
  have eqn : rewritePathRange src s.window.pos (s.window.pos+s.old.size) text = emit src ws := by
    rw [geom.2.2.2.2,geom.2.2.2.1]
    simpa [PlainForce.Plan.output,options,geom.2.2.1,ws] using out
  return ⟨fittedPlain s ⟨shape.1,shape.2.1,shape.2.2.1⟩ eqn fresh (Option.isNone_iff_eq_none.mp shape.2.2.2.2.1)
    (requested ▸ names) (Option.isNone_iff_eq_none.mp shape.2.2.2.1)⟩
end OrdinaryFitting.SourceClass
#print axioms OrdinaryFitting.SourceClass.selectedBody
