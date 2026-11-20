import RehomeChoice
namespace ElfDenotation.RehomeChoice
open Growth LocalRoles RoleCore NameOnly.RuntimeCore DirectBoundary GapInsertion TypedGapInsertion
open private uniqueProgram in readPlacement
def priorQualification (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) : Except String (QualificationFor policy src text) := do
  let b ← readBoundary src
  let ps := b.image.programs
  let (rx,ri) ← uniqueProgram ps (fun p => p.kind.val == 1 && p.flags.val == 5) "RX selection"
  let (rw,wi) ← uniqueProgram ps (fun p => p.kind.val == 1 && p.flags.val == 6) "RW selection"
  let (relro,li) ← uniqueProgram ps (fun p => p.kind.val == 0x6474e552) "RELRO selection"
  let (dyn,di) ← uniqueProgram ps (fun p => p.kind.val == 2) "DYNAMIC selection"
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites src b
  let poolSite ← PathWindowEdit.poolSectionSite src b
  if h : sourcePlacement? true src b .runpath text rx rw relro dyn ri wi li di sym got ss poolSite = true then
    let u ← qualifyUseful h policy
    return ⟨u.1,b,rx,rw,relro,dyn,ri,wi,li,di,sym,got,ss,poolSite,h,u.2.down⟩
  else throw "source placement"


private theorem map_bind' (x : Except ε α) (f : α → Except ε β) (g : β → γ) :
    (x >>= f).map g = (x >>= fun a => (f a).map g) := by cases x <;> rfl
private theorem map_if' (p : Prop) [Decidable p] (f : p → Except ε α) (g : ¬p → Except ε α) (j : α → β) :
    (dite p f g).map j = dite p (fun h => (f h).map j) (fun h => (g h).map j) := by split <;> rfl
theorem placement_projection (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) :
    qualifyFor policy src text = priorQualification policy src text := by
  simp only [qualifyFor,readPlacement,priorQualification,map_bind',map_if']
  rfl
end ElfDenotation.RehomeChoice
