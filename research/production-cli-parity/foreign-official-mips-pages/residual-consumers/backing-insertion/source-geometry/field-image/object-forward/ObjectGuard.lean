import ObjectMeaning
open Patchelf Elf ClassView Fields Columns
namespace Fields.Objects

def PagePairs (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (os : List ObjectLocation) : List World → List World → Prop
  | [],[] => True
  | a::as,b::bs => a.1=b.1 ∧ (∀ o∈os, Memory src p m es a.2.1 b.2.1 o.memory) ∧
      PagePairs src p m es os as bs
  | _,_ => False

def observePage (v : View) (src : ByteArray) (os : List ObjectLocation) (w : World) := do
  return (w.1,← objectValues v src w.2.1 os)

private theorem paired (v w : View) (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (os : List ObjectLocation)
    (phys : ∀ o∈os, ∀ q, o.file=some q → Filed src p m es q) (as bs : List World)
    (pages : PagePairs src p m es os as bs) :
    as.mapM (observePage v src os)=bs.mapM (observePage w out (os.map (moved p))) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [PagePairs]
  | cons a as ih =>
    cases bs with
    | nil => exact False.elim pages
    | cons b bs =>
      obtain ⟨same,memo,rest⟩ := pages
      simp only [List.mapM_cons,ih bs rest,observePage,values v w src p m es hp em _ _ os phys memo,same]

theorem guard (src : ByteArray) (orig v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (source : view src=.ok orig) (loc : objectLocations orig src=.ok os)
    (computed : plannedLocations v p es=.ok (os.map (moved p)))
    (rights : LocationRights p m es (projected v p es))
    (old : phtWorlds orig (fun i => orig.format.field src orig.format.program (orig.phBase i)) .both=.ok before)
    (schedule : phtWorlds (projected v p es) (progs v p es) .both=.ok after)
    (files : ∀ o∈os, ∀ q, o.file=some q → Filed src p m es q)
    (pages : PagePairs src p m es os before after)
    (read : mipsPathObjects src=.ok observed) : mipsPathObjects out=.ok observed := by
  let w := projected v p es
  have osout := (openedLocations v p m es hp em rights).trans computed
  have newPages := worlds_congr w (fun i => w.format.field out w.format.program (w.phBase i))
    (progs v p es) .both (fun i hi => phtFields v p m es hp g em ⟨i,hi⟩)
  dsimp only [w] at newPages
  have vv := fresh v p m es hp g em
  unfold mipsPathObjects at read ⊢
  rw [source] at read
  simp only [bind,Except.bind,loc,old] at read
  rw [vv]
  simp only [bind,Except.bind,osout,newPages,schedule]
  exact (paired orig w src p m es hp em os files before after pages).symm.trans read

end Fields.Objects
#print axioms Fields.Objects.guard
