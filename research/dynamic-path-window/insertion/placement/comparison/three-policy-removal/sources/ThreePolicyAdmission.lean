import ThreePolicyRemoval
namespace ElfDenotation.ThreePolicyRemoval
open Growth LocalRoles RoleCore SharedDocument DirectBoundary GapInsertion TypedGapInsertion
open UsefulConstruction VersionWindowReplay NameOnly.RuntimeCore SharedDynamicFormat RuntimeTrailingRemoval
open private uniqueProgram in RehomeChoice.qualify
open private nextRow in SingleSourceNewText.run

/-- Construct evidence of the existing pool policies using input reads and requested resources only. -/
def pool (src : Buffer) (text : Text) : Except String (PLift (SymbolRunpathChoice.Useful src text)) := do
  let c ← SymbolRunpathChoice.capture src
  match PoolSlot.prepare src text with
  | .ok p =>
    if ok : SymbolRunpathChoice.clear c (SymbolRunpathChoice.storedWrites c.runtime) then
      return ⟨c,Or.inl ⟨⟨p.before,p.slots.next,p.slots.got,p.code.index,p.source,p.slots.room,p.code.denotes⟩,ok⟩⟩
  | .error _ => pure ()
  let s := c.runtime
  let ⟨p,de⟩ ← MonadAttach.attach (SharedDynamicFormat.decode owners src s.order s.programs)
  let ⟨last,read⟩ ← MonadAttach.attach (nextRow src s.order p s.owner)
  letI : Decidable (nextRow src s.order p s.owner = .ok last) := isTrue read
  if g : SingleSourceNewText.Resources src s.order s.header p s.owner text last then
    if ok : SymbolRunpathChoice.clear c (SymbolRunpathChoice.freshWrites s p.pool text) then
      have stage := CommonRemoval.stages c.inputRead
      return ⟨c,Or.inr ⟨s.order,s.header,s.programs,p,s.owner,last,stage.1,stage.2.1,de,stage.2.2.1,g,ok⟩⟩
    else throw "fresh slot overlaps selected symbols"
  else throw "no original pool source resources"

def rehome (src : Buffer) (text : Text) : Except String (PLift (Useful src text)) := do
  let ⟨b,br⟩ ← MonadAttach.attach (readBoundary src)
  let programs := b.image.programs
  let ⟨(rx,ri),hr⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 5) "RX selection")
  let ⟨(rw,wi),hw⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 6) "RW selection")
  let ⟨(relro,li),hl⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 0x6474e552) "RELRO selection")
  let ⟨(dyn,di),hd⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 2) "DYNAMIC selection")
  let ⟨(sym,got,ss),hs⟩ ← MonadAttach.attach (PathWindowEdit.qualifiedSites src b)
  let ⟨ps,hp⟩ ← MonadAttach.attach (PathWindowEdit.poolSectionSite src b)
  if h : sourcePlacement? true src b .runpath text rx rw relro dyn ri wi li di sym got ss ps = true then
    let ⟨u,hu⟩ ← MonadAttach.attach (qualifyUseful h)
    let c := sourcePlacement_iff.mp h
    if extra : RehomeRemoval.Geometry c ∧ RehomeReferences.SymbolClear b (versionLocations c).1 (versionLocations c).2 (requestedDynamicSize b .runpath text-16) = true then
      return ⟨Or.inr ⟨⟨b,rx,rw,relro,dyn,ri,wi,li,di,sym,got,ss,ps,u.1,h,u.2.down,extra⟩,by
        refine ⟨⟨u.1,b,rx,rw,relro,dyn,ri,wi,li,di,sym,got,ss,ps,h,u.2.down⟩,?_⟩
        simp only [RehomeChoice.qualify]
        -- Convert attached success evidence to ordinary equations for the original program.
        change readBoundary src = .ok b at br
        change uniqueProgram programs _ _ = .ok (rx,ri) at hr
        change uniqueProgram programs _ _ = .ok (rw,wi) at hw
        change uniqueProgram programs _ _ = .ok (relro,li) at hl
        change uniqueProgram programs _ _ = .ok (dyn,di) at hd
        change PathWindowEdit.qualifiedSites src b = .ok (sym,got,ss) at hs
        change PathWindowEdit.poolSectionSite src b = .ok ps at hp
        change qualifyUseful h = .ok u at hu
        dsimp only [programs] at hr hw hl hd
        simp only [br,hr,hw,hl,hd,hs,hp,h,hu,Bind.bind,Except.bind,↓reduceDIte,Pure.pure,Except.pure]⟩⟩
    else throw "current-file removal geometry or symbol clearance"
  else throw "source placement"


def discover (src : Buffer) (text : Text) : Except String (PLift (Useful src text)) :=
  match pool src text with
  | .ok h => .ok ⟨Or.inl h.down⟩
  | .error _ => rehome src text
end ElfDenotation.ThreePolicyRemoval
