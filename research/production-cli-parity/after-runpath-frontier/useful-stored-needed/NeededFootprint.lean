import StoredNeeded

namespace Patchelf.Research.NeededFootprint
open Elf ClassView

/-- A successful query reports the slices that determine its result. -/
structure Q (α : Type) where
  run : ByteArray → Except String (α × List Span)
  replay : ∀ {src dst x ss}, run src = .ok (x,ss) →
    (∀ s ∈ ss, s.bytes dst = s.bytes src) → run dst = .ok (x,ss)

def give (x : α) : Q α := ⟨fun _ => .ok (x,[]), fun eq _ => eq⟩
def fail (why : String) : Q α := ⟨fun _ => .error why, fun e => by cases e⟩

def thenQ (q : Q α) (k : α → Q β) : Q β where
  run file := do
    let (a,ss) ← q.run file
    let (b,ts) ← (k a).run file
    return (b,ss++ts)
  replay := by
    intro src dst x ss h frame
    cases hq : q.run src with
    | error e => simp [hq,Bind.bind,Except.bind] at h
    | ok a =>
      obtain ⟨a,ls⟩ := a
      cases hk : (k a).run src with
      | error e => simp [hq,hk,Bind.bind,Except.bind] at h
      | ok b =>
        obtain ⟨b,rt⟩ := b
        simp [hq,hk,Bind.bind,Except.bind,pure,Except.pure] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [q.replay hq (fun s hs => frame s (List.mem_append_left _ hs))]
        simp [Bind.bind,Except.bind,(k a).replay hk (fun s hs => frame s (List.mem_append_right _ hs)),
          pure,Except.pure]

instance : Monad Q where pure := give; bind := thenQ

def fetch (s : Span) : Q ByteArray where
  run src := .ok (s.bytes src,[s])
  replay := by
    intro src dst x ss eq fr
    cases eq
    rw [fr s (by simp)]

def liftE : Except String α → Q α | .ok a => pure a | .error e => fail e
def guardQ (b : Bool) (why : String) : Q Unit := liftE (need b why)

end Patchelf.Research.NeededFootprint
