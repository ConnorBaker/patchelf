import Admission
import PriorWheel
open Editor Header Dynamic Wheel Migration

namespace Migration
theorem sequence {a b : Option α} {f g : α → Option β} (prior : Includes a b)
    (next : ∀ v, Includes (f v) (g v)) : Includes (a >>= f) (b >>= g) := by
  intro z h
  obtain ⟨v,original,rest⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨v,prior v original,next v z rest⟩

theorem first {src file old new path} :
    Includes (oldFirst src file old new path) (Wheel.first src file old new path) := by
  unfold oldFirst Wheel.first
  apply sequence forced; intro a
  exact fun _ h => h

theorem second {src old new} : Includes (oldSecond src old new) (Wheel.second src old new) := by
  unfold oldSecond Wheel.second oldTicket Wheel.ticket
  have mapping {α β : Type} {x y : Option α} (f : α → β) (h : Includes x y) : Includes (x.map f) (y.map f) := by
    intro z old
    obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp old
    rw [h a found];rfl
  exact mapping _ (names _)

theorem wheel {src file old new path} : Includes (oldConstruct src file old new path) (Wheel.construct src file old new path) := by
  unfold oldConstruct Wheel.construct
  apply sequence first
  rintro ⟨ws,stage,finish⟩
  apply sequence second
  intro q; exact fun _ h => h
end Migration
#print axioms Migration.wheel
