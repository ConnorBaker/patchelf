import CallbackPublic
import Tagged

open Editor Header Dynamic
open private options.eq_7 from Main
open private pageSize in options.eq_7

/-- Both old command spellings are instances of the parser-indexed public family. -/
def oldPage (explicit : Bool) : CallbackPublic.Page :=
  if explicit then .given "65536" 65536 (by unfold pageSize; cbv) else .omitted

example (file path : String) (force explicit print after : Bool) :
    CallbackPublic.args file path force (oldPage explicit) print after =
      let report := if print then ["--print-rpath"] else []
      let edit := (if force then ["--force-rpath"] else []) ++
        (if explicit then ["--page-size","65536"] else []) ++ ["--set-rpath",path]
      (if after then edit ++ report else report ++ edit) ++ [file] := by
  cases explicit <;> rfl

private def erased (r : CallbackSource.Resource) : TaggedSource.Resource :=
  ⟨r.page,r.stop,r.next,r.arr,r.len,r.va,r.legacy,r.writes⟩

private theorem step (x : Except String α) (f : α → Except String γ) (g : α → Except String β)
    (k : β → Except String γ) (h : ∀ v, f v = g v >>= k) : (x >>= f) = (x >>= g) >>= k := by
  rw [bind_assoc,funext h]
private theorem choice (c : Prop) [Decidable c] (p q : Except String γ) (a b : Except String β)
    (k : β → Except String γ) (h : p = a >>= k) (g : q = b >>= k) :
    (if c then p else q) = (if c then a else b) >>= k := by split <;> assumption

set_option maxHeartbeats 1800000 in
private theorem sameAcquisition (src path : ByteArray) (tag : Nat) :
    TaggedSource.acquire src path tag = (CallbackSource.acquire src path tag >>= fun r => pure (erased r)) := by
  unfold TaggedSource.acquire CallbackSource.acquire
  dsimp only
  repeat' first
    | rfl
    | (apply step; intro v; try dsimp only)
    | apply choice
  rename_i type machine ps ss sc dyn str ver arr pd l relro rows ptr size strva strsize verdef
  generalize memorySupport src ps.snd ss.snd (some dyn) none (some (List.filter (compatible ps.snd) pageSizes)) = op
  cases op <;> try dsimp only
  all_goals repeat' first
    | rfl
    | (apply step; intro v; try dsimp only)
    | apply choice

theorem whenAligned (src path : ByteArray) (tag : Nat) (request : Option Nat)
    (alignment : ∀ r, CallbackSource.acquire src path tag = .ok r → r.accepts request = true) :
    TaggedFirst.realize src path tag = FirstRunpath.realize src path tag request := by
  rw [TaggedFirst.realize,FirstRunpath.realize,sameAcquisition]
  cases h : CallbackSource.acquire src path tag with
  | error => rfl
  | ok r => simp [bind,Except.bind,alignment r h]; rfl

theorem omitted (src path : ByteArray) (tag : Nat) :
    TaggedFirst.realize src path tag = FirstRunpath.realize src path tag none :=
  whenAligned src path tag none (by intros; rfl)
