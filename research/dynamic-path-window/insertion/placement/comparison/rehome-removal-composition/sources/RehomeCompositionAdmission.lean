import RehomeRemovalComposition
namespace ElfDenotation.RehomeRemoval
open Growth LocalRoles RoleCore DirectBoundary GapInsertion TypedGapInsertion
open private uniqueProgram in RehomeChoice.qualify

/-- One election of the current source certifies both the original detector and resources for deletion. -/
structure Admission (src : Buffer) (text : Text) : Type where
  ready : Ready src text
  found : ∃ q, RehomeChoice.qualify src text = .ok q

def discover (src : Buffer) (text : Text) : Except String (Admission src text) := do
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
    if extra : Resources (sourcePlacement_iff.mp h) then
      return ⟨⟨b,rx,rw,relro,dyn,ri,wi,li,di,sym,got,ss,ps,u.1,h,u.2.down,extra⟩,by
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
        simp only [br,hr,hw,hl,hd,hs,hp,h,hu,Bind.bind,Except.bind,↓reduceDIte,Pure.pure,Except.pure]⟩
    else throw "current-file removal geometry or symbol clearance"
  else throw "source placement"

theorem normal (a : Admission src text) :
    ∃ set, RehomeChoice.set src text = .ok set ∧ ∃ del, StableRemoval.remove set.target = .ok del ∧
      SymbolRunpathChoice.observe del.target = SymbolRunpathChoice.observe src := by
  obtain ⟨q,found⟩ := a.found
  exact compose a.ready found
end ElfDenotation.RehomeRemoval
