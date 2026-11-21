import PayloadPair
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image CLI
namespace I386Object

private def file (p : Model) (g : p.Frame) (orig : ByteArray) (o : ObjectLocation) :
    Except String (PLift (o.file.map (·.bytes orig)=(movedLocation p o).file.map (·.bytes p.out))) := do
  match h : o.file with
  | none => return ⟨by simp [movedLocation,h]⟩
  | some q =>
    let ⟨e⟩ ← kept p g orig q
    return ⟨by simp [movedLocation,h,e]⟩

private def values (p : Model) (g : p.Frame) (w : Geometry p) (orig : ByteArray) (v : View)
    (ls : List LoadPages) (xs : List ObjectLocation) : Except String (PLift
    (objectValues v orig ls xs=objectValues p.v p.out w.pages (xs.map (movedLocation p)))) := do
  match xs with
  | [] => return ⟨rfl⟩
  | x::rest =>
    let ⟨disk⟩ ← file p g orig x
    let ⟨mem⟩ ← memory p g w orig v ls x.memory
    let ⟨tail⟩ ← values p g w orig v ls rest
    return ⟨by
      simp only [objectValues,List.map_cons,List.mapM_cons] at tail ⊢
      rw [tail,disk,mem]
      rfl⟩

private instance : DecidableEq Span := fun ⟨x,a⟩ ⟨y,b⟩ =>
  if h : x=y ∧ a=b then isTrue (by simp [h.1,h.2]) else isFalse (by intro e; cases e; exact h ⟨rfl,rfl⟩)
private instance : DecidableEq ObjectLocation := fun ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ =>
  if k : a=e ∧ b=f ∧ c=g ∧ d=h then isTrue (by simp [k.1,k.2.1,k.2.2.1,k.2.2.2])
  else isFalse (by intro eq;cases eq;exact k ⟨rfl,rfl,rfl,rfl⟩)

def acquire (orig : ByteArray) (p : Model) (g : p.Frame) (w : Geometry p) :
    Except String {vs // i386PathObjects orig=.ok vs ∧ i386PathObjects p.out=.ok vs} := do
  let ⟨v,oldView⟩ ← getRead (view orig)
  match pages : v.i386Pages orig with
  | none => throw "missing original i386 object mapping"
  | some ls =>
    let ⟨xs,oldLoc⟩ ← getRead (objectLocations v orig)
    let ⟨ys,newLoc⟩ ← getRead (ModelLocations p)
    let ⟨same⟩ ← demand (ys=xs.map (movedLocation p)) "projected symbol/section owner changed"
    let ⟨atLoc⟩ ← locations p g
    let ⟨vs,oldValues⟩ ← getRead (objectValues v orig ls xs)
    let ⟨equiv⟩ ← values p g w orig v ls xs
    return ⟨vs,by
      simp only [i386PathObjects,oldView,pages,w.parsed,w.mapped,oldLoc,atLoc,newLoc,same,
        bind,Except.bind,oldValues,←equiv,and_self]⟩

end I386Object
#print axioms I386Object.acquire
