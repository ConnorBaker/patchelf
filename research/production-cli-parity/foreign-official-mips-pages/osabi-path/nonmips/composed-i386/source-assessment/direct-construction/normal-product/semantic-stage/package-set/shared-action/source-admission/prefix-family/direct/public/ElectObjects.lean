import NoteWindows
import ImportAcquisition
import ReadElection
open Patchelf Elf CLI ClassView StoredNeeded I386Image I386Insertion I386Object
namespace PrefixFamily
private def fileWindow (p : Model) (src : ByteArray) (s : Span) : Except String (PLift (FileRight p src s)) := do
  let ⟨b,w⟩ ← demand (s.pos+s.len≤p.src.size ∧ Window p.cut p.advance p.move s) "object window backing"
  let ⟨k⟩ ← demand (ModeVersions.assignedWindow p.src p.ws s b=s.bytes src) "original object content"
  return ⟨⟨b,w,k⟩⟩
private def memoryWindow (p : Model) (src : ByteArray) (old pages : List LoadPages) (s : Span) :
    Except String (PLift (MemoryRight p src old pages s)) := do
  if z : shortZero old s=true ∧ shortZero pages s=true then return ⟨Or.inl z⟩
  let ⟨off⟩ ← demand (shortZero old s=false ∧ shortZero pages s=false) "object zero origin"
  let ⟨a,old⟩ ← takeOpt (pageOrigin old s) "original object origin"
  let ⟨right⟩ ← demand (pageOrigin pages s=some (moved p ⟨a,s.len⟩).pos ∧ a+s.len≤src.size ∧
      (moved p ⟨a,s.len⟩).pos+s.len≤p.size) "projected object origin"
  let ⟨file⟩ ← fileWindow p src ⟨a,s.len⟩
  return ⟨Or.inr ⟨off,a,old,right,file⟩⟩

deriving instance DecidableEq for Span, ObjectLocation

def objectWindows (p : Model) (src : ByteArray) (pages : List LoadPages) :
    Except String (ObjectWindows p pages src) := do
  let ⟨v,view⟩ ← getRead (view src)
  let ⟨ls,pg⟩ ← takeOpt (v.i386Pages src) "original pages"
  let ⟨xs,old⟩ ← getRead (objectLocations v src)
  let ⟨ys,ysRead⟩ ← getRead (ModelLocations p)
  let ⟨perm⟩ ← demand (ys=xs.map (movedLocation p)) "source object locations"
  let ⟨h,s⟩ ← demand ((∀ i : Fin p.v.sections.size, p.support p.format.sectionTable (p.v.shBase i)) ∧
    ∀ a∈p.v.sections.zipIdx.toList,a.1.kind=2 ∨ a.1.kind=11 →
      ∀ j : Fin (a.1.file.len/p.format.symbol.size),p.support p.format.symbol (a.1.file.pos+j.val*p.format.symbol.size)) "symbol bounds"
  let ⟨vs,data⟩ ← getRead (objectValues v src ls xs)
  let ⟨files⟩ ← ImportPlacement.allIn (P:=fun (o : ObjectLocation) => ∀ q, o.file=some q → FileRight p src q) xs fun o _ => do
    match eq : o.file with
    | none => return ⟨fun _ e => by rw [eq] at e; contradiction⟩
    | some a =>
      let ⟨r⟩ ← fileWindow p src a
      return ⟨fun _ e => Option.some.inj (eq.symm.trans e) ▸ r⟩
  let ⟨mem⟩ ← ImportPlacement.allIn xs fun o _ => memoryWindow p src ls pages o.memory
  return ⟨v,ls,xs,view,pg,old,ysRead.trans (congrArg Except.ok perm),h,s,⟨vs,data⟩,files,mem⟩
end PrefixFamily
