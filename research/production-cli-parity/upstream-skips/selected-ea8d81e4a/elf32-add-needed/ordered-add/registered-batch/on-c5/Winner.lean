import AddRetained
import Patchelf.Elf.SourceInsertion.WindowCache
open Patchelf Elf CLI ClassView I386Image OrderedAdd OrderedAddRetention
namespace AcceptedAdd

abbrev policy (src : ByteArray) : Option Prefix := (sourceAnchor src).map fun _ => .first

abbrev Uncached (b : ByteArray) := ∃ rs, (StoredNeeded.noRuntimeCache b.size).run b=.ok ((),rs)

inductive Answer (src name : ByteArray) (r : Except String ByteArray) (P : ByteArray → Prop) (more : List ByteArray := []) where
| miss (why : String) (result : r=.error why)
| placed (out : ByteArray) (result : r=.ok out) (effect : Nonempty (Witness src name out (policy src) more))
    (retained : Retained src out) (cache : Uncached out) (observation : P out)

def outcome (src name : ByteArray) (page : Nat) (compact : Bool) (more : List ByteArray) (P : ByteArray → Prop)
    (observe : (p : Plan src name (policy src) more) → Except String (PLift (P p.image.out))) :
    Except String (Answer src name (checkedAddLayout src name page compact (policy src) more) P more) := do
  match prepared : prepareLayout src name page compact (policy src) more with
  | .error why => return .miss why (by simp [checkedAddLayout,prepared,bind,Except.bind])
  | .ok p =>
    let ⟨a,before⟩ ← getRead (i386PathObjects src)
    let ⟨b,future⟩ ← I386Object.forecast p.image p.frame p.world
    match b with
    | .error why => return .miss why (by simp [checkedAddLayout,prepared,before,future,bind,Except.bind])
    | .ok b =>
      if equal : a=b then
        let ⟨is,old,new⟩ ← ImportPlacement.atPrepared src (more.foldr (fun n t => t ++ n.push 0) ByteArray.empty ++ name) p.image p.rows p.frame p.world p.active
        let e : Retained src p.image.out := ⟨a,is,before,equal ▸ future,old,new⟩
        let ⟨cache⟩ ← p.image.cacheReads src p.frame
        let ⟨compiled⟩ ← observe p
        return .placed p.image.out (candidate p prepared e) p.effect e cache compiled
      else
        letI : LawfulBEq ByteArray := byteArrayLawfulBEq
        have conflict : (a==b)=false := by simp [equal]
        return .miss "inconsistent NEEDED realization" (by
          simp [checkedAddLayout,prepared,before,future,conflict,need,bind,Except.bind])

def winnerWith (src name : ByteArray) (page : Nat) (more : List ByteArray) (P : ByteArray → Prop)
    (observe : (p : Plan src name (policy src) more) → Except String (PLift (P p.image.out))) :
    Except String {out : ByteArray // addBeforeDynamic src name page (policy src) more=.ok out ∧
      Nonempty (Witness src name out (policy src) more) ∧ Nonempty (Retained src out) ∧ Uncached out ∧ P out} := do
  match ← outcome src name page true more P observe with
  | .placed out read cert keep cache compiled => return ⟨out,by simp [addBeforeDynamic,read],cert,⟨keep⟩,cache,compiled⟩
  | .miss _ refusal =>
    match ← outcome src name page false more P observe with
    | .miss why _ => throw why
    | .placed out read cert keep cache compiled => return ⟨out,by simp [addBeforeDynamic,refusal,read],cert,⟨keep⟩,cache,compiled⟩
def winner (src name : ByteArray) (page : Nat) (more : List ByteArray := []) :
    Except String {out : ByteArray // addBeforeDynamic src name page (policy src) more=.ok out ∧
      Nonempty (Witness src name out (policy src) more) ∧ Nonempty (Retained src out) ∧ Uncached out} := do
  let ⟨out,run,effect,retained,cache,_⟩ ← winnerWith src name page more (fun _ => True) (fun _ => pure ⟨trivial⟩)
  return ⟨out,run,effect,retained,cache⟩
end AcceptedAdd
#print axioms AcceptedAdd.winner
