import DedicatedResources

namespace CarrierAssignments
open Editor Editor.Header Editor.ResolutionNote Acquisition DedicatedReads
open private noteEntries originAt from Editor.ResolutionView

/-- Solve one nested observation for the byte values its individual fetches require. -/
structure Need (q : Reading α) (want : α) where
  cells : Claims
  reads : ∀ c, (∀ x ∈ cells, Reads c (fetch x.1) x.2) → Reads c q want

/-- Interpret a solved family of requests on any file supplying its cells. -/
theorem Need.eval {q : Reading α} (n : Need q target) (out : ByteArray)
    (bound : ∀ x ∈ n.cells, x.1.bytes out = x.2) : q.run.run out = .ok target :=
  ResidualFile.answer_sound _ _ _ bound (n.reads n.cells (fun _ m => DedicatedSource.fetch_of_bytes bound m))

private def cell (a : Area) (b : ByteArray) : Need (fetch a) b :=
  ⟨[(a,b)],fun _ h => h _ (.head _)⟩

private def done (x : α) : Need (pure x) x := ⟨[],fun c _ => Reads.pure c x⟩

private def pairWith (f : α → β → γ) (a : Need q x) (b : Need r y) :
    Need (do let i ← q; let j ← r; return f i j) (f x y) :=
  ⟨a.cells ++ b.cells,fun c h => (a.reads c fun _ m => h _ (List.mem_append_left _ m)).bind
    ((b.reads c fun _ m => h _ (List.mem_append_right _ m)).bind (Reads.pure _ _))⟩

private def listLoop? {q : α → Reading β} (one : ∀ x y, Option (Need (q x) y)) :
    (xs : List α) → (ys acc : List β) → Option (Need (List.mapM.loop q xs acc) (acc.reverse ++ ys))
  | [], [], acc => some ⟨[],fun c _ => by simpa [List.mapM.loop] using Reads.pure c acc.reverse⟩
  | x :: xs, y :: ys, acc => do
    let a ← one x y
    let b ← listLoop? one xs ys (y :: acc)
    return ⟨a.cells ++ b.cells,fun c h =>
      (a.reads c fun _ m => h _ (List.mem_append_left _ m)).bind (by
        simpa using b.reads c fun _ m => h _ (List.mem_append_right _ m))⟩
  | _, _, _ => none

private def list? {q : α → Reading β} (one : ∀ x y, Option (Need (q x) y))
    (xs : List α) (ys : List β) : Option (Need (xs.mapM q) ys) :=
  listLoop? one xs ys []

private def page? (a : Option Area) (b : Option ByteArray) : Option (Need (a.mapM fetch) b) :=
  match a,b with
  | none,none => some (done none)
  | some x,some y => some ⟨[(x,y)],fun c h => (h _ (.head _)).bind (Reads.pure c (some y))⟩
  | _,_ => none

def packets (size : Nat) (ss ps : Array Entry) (origin := originAt) : Reading (Carriers ByteArray) := do
  let sections ← (ss.toList.filter (·.kind == 7)).mapM fun s => fetch s.file
  let segments ← (ps.toList.filter (·.kind == 4)).mapM fun p => do
    let mapped ← pageSizes.mapM fun q => (origin size ps p q).mapM fetch
    return (← fetch p.file,mapped)
  return (sections,segments)

/-- The directory fixes the order and optionality of all the roots. Each byte value
    comes from the requested meaning. No candidate file is an argument. -/
def packets? (size : Nat) (ss ps : Array Entry) (target : Carriers ByteArray) (origin := originAt) :
    Option (Need (packets size ss ps origin) target) := do
  let s ← list? (q := fun (r : Entry) => fetch r.file)
    (fun r b => some (cell r.file b)) (ss.toList.filter (·.kind == 7)) target.1
  let t ← list? (q := fun (p : Entry) => do
      let mapped ← pageSizes.mapM fun q => (origin size ps p q).mapM fetch
      return (← fetch p.file,mapped))
    (fun p (b,bs) => do
      let pages ← list? (q := fun q => (origin size ps p q).mapM fetch)
        (fun q v => page? (origin size ps p q) v) pageSizes bs
      return pairWith (fun pages file => (file,pages)) pages (cell p.file b))
    (ps.toList.filter (·.kind == 4)) target.2
  return pairWith Prod.mk s t

theorem opaqueReads {c : Claims} {size : Nat} {head : ByteArray} {ss ps : Array Entry}
    (h : Reads c (fetch ⟨0,64⟩) head)
    (s : Reads c (noteEntries head size false) ss) (t : Reads c (noteEntries head size true) ps)
    (v : Need (packets size ss ps) target) (cells : ∀ x ∈ v.cells, Reads c (fetch x.1) x.2) :
    Reads c (carriers size fetch) target :=
  h.bind (s.bind (t.bind (v.reads c cells)))

end CarrierAssignments
