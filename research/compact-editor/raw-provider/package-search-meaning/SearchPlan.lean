import Editor.ResolutionSearch
open Editor

namespace PackageSearch
inductive Request
  | eligible (file : ByteArray)
  | deferred (directory : ByteArray)
  | readable (file : ByteArray)
  | trace (message : ByteArray)
  deriving Inhabited

/-- The ordered filesystem questions whose answers determine the command's result. -/
inductive Search (α : Type) where
  | done (value : α)
  | ask (request : Request) (next : Bool → Search α)

def Search.bind (s : Search α) (k : α → Search β) : Search β :=
  match s with
  | .done a => k a
  | .ask q next => .ask q fun b => (next b).bind k

instance : Monad Search where
  pure := .done
  bind := Search.bind

def question (q : Request) : Search Bool := .ask q .done
def report (b : ByteArray) : Search Unit := .ask (.trace b) fun _ => .done ()

def Search.run [Monad m] (reply : Request → m Bool) : Search α → m α
  | .done a => pure a
  | .ask q next => do (next (← reply q)).run reply

def shrink (p : ByteArray) (needed prefixes : List ByteArray) (debug : Bool) :=
  SearchPath.shrink (question ∘ .eligible) p needed prefixes (if debug then some report else none)

def build (names : List (Nat × ByteArray)) (debug : Bool) :=
  ResolutionSearch.resolve (question ∘ .deferred) (question ∘ .readable) names
    (if debug then some report else none)

/-- The complete executed prefix, including repeated lookups and diagnostics, on a changing world. -/
def Search.forecast (model : Request → StateM σ Bool) (s : Search α) (state : σ) : α × σ × List (Request × Bool) :=
  match s with
  | .done a => (a,state,[])
  | .ask q next =>
    let (b,mid) := model q state
    let (a,last,rest) := (next b).forecast model mid
    (a,last,(q,b)::rest)

inductive Replies (reply : Request → IO Bool) : List (Request × Bool) → Void IO.RealWorld → Void IO.RealWorld → Prop
  | nil : Replies reply [] w w
  | cons : reply q w = .ok b mid → Replies reply ps mid last → Replies reply ((q,b)::ps) w last

theorem Search.replay (s : Search α) (model : Request → StateM σ Bool) (state : σ)
    (h : Replies reply (s.forecast model state).2.2 w last) :
    s.run reply w = .ok (s.forecast model state).1 last := by
  induction s generalizing state w with
  | done x => cases h; rfl
  | ask q next ih =>
    simp only [forecast] at h ⊢
    cases h with
    | cons eq more =>
      change EST.bind (reply q) _ w = _
      simp only [EST.bind,eq]
      exact ih _ _ more

end PackageSearch
