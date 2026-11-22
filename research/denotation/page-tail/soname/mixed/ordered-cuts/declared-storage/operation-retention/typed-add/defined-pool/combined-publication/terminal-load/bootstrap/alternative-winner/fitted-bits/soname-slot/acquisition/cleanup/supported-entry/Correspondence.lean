import EntryCore
import Recorded
open Patchelf Elf ClassView EntryObservation
namespace EntryObservation
theorem read_point (v : View) (ls : List LoadPages) (b : ByteArray) (a n : Nat) :
    Prod.fst <$> readWithOrigin v ls b a n = v.runtimeBytes (some ls) b a n := by
  unfold readWithOrigin
  cases h : v.runtimeOrigin (some ls) b a n with
  | ok r => simp only [View.runtimeBytes,h]; rfl
  | error e => cases v.runtimeBytes (some ls) b a n <;> rfl

theorem sameSample (b : ByteArray) : Prod.fst <$> recorded b = sample b := by
  unfold recorded sample
  cases e : view b with
  | error _ => rfl
  | ok v =>
    dsimp only [bind,Except.bind]
    split <;> rename_i h
    all_goals try rfl
    all_goals cases ha : InitialLoadTail.activation v b .linuxMain <;> try rfl
    all_goals rename_i x
    all_goals rcases x with ⟨ls,anchor⟩
    all_goals dsimp only [bind,Except.bind,pure,Except.pure]
    all_goals rw [← read_point v ls b]
    all_goals cases hc : readWithOrigin v ls b _ 20 <;> try rfl
    all_goals rename_i c
    all_goals rcases c with ⟨code,rs⟩
    all_goals dsimp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
    all_goals cases hi : need _ "different registered entry" <;> try rfl
    all_goals dsimp only [bind,Except.bind,pure,Except.pure]
    all_goals rw [← read_point v ls b]
    all_goals cases hd : readWithOrigin v ls b _ 1 <;> rfl
end EntryObservation
#print axioms EntryObservation.sameSample
