import ObjectReads
import Backing
open Patchelf Elf ClassView Fields Columns
namespace Fields.Objects

def prior (p : PlacementImage) (pos : Nat) := if pos < p.cut then pos else pos-p.advance
def readField (p : PlacementImage) (es : List Assignment) (s : Schema) (pos : Nat) :=
  cols p es s (prior p pos)

structure LocationRights (p : PlacementImage) (m : Move) (es : List Assignment) (w : View) : Prop where
  headers : ∀ i : Fin w.sections.size, RecordAt p m es p.format.sectionTable (prior p (w.shBase i)) (w.shBase i)
  symbols : ∀ (t : ClassView.Section) i, (t,i) ∈ w.sections.zipIdx → t.kind=2 ∨ t.kind=11 →
    ∀ j : Fin (t.file.len/p.format.symbol.size), let pos := t.file.pos+j.val*p.format.symbol.size
    RecordAt p m es p.format.symbol (prior p pos) pos

def plannedLocations (v : View) (p : PlacementImage) (es : List Assignment) :=
  nominal (projected v p es) (p.staged.size+p.advance) (readField p es)

theorem openedLocations (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (rights : LocationRights p m es (projected v p es)) :
    objectLocations (projected v p es) out = plannedLocations v p es := by
  obtain ⟨out',e,sz,_⟩ := image p m es hp
  rw [em] at e; cases e
  let w := projected v p es
  refine (actual w out).symm.trans ?_
  rw [sz]
  unfold plannedLocations nominal
  refine objectLocations_eq false w (w.format.field out) (readField p es) (p.staged.size+p.advance) (2^32) false (fun _ _ => false) (fun _ _ => false) ?_ ?_ ?_
  · intro i hi
    exact openedRecord p m es hp em _ _ _ (rights.headers ⟨i,by simpa using hi⟩)
  · intro t i mem kind j hb
    exact openedRecord p m es hp em _ _ _ (rights.symbols t i mem kind ⟨j,hb⟩)
  · intros; rfl

end Fields.Objects
