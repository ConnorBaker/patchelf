import SharedPath
import RetiredPathSuccess

namespace SharedPath
open Editor Editor.Header ElfTheory DedicatedSource SharedRealization
open private has from DedicatedResources

/-- The public bytes are the first complete result in the two original placements. -/
theorem selection (src name : ByteArray) (force : Bool) (policy : Retirement) (extra : List Area) :
    (set? src name force policy extra).map Subtype.val =
      ((candidate? src name force policy extra false).map Subtype.val <|>
       (candidate? src name force policy extra true).map Subtype.val) := by
  cases a : candidate? src name force policy extra false <;>
    cases b : candidate? src name force policy extra true <;> simp [set?,a,b]

theorem sufficient (fit : (candidate? src name force policy extra stay).map Subtype.val = some bytes) :
    (set? src name force policy extra).isSome ∧
    ((stay = true → (candidate? src name force policy extra false).isNone) →
      (set? src name force policy extra).map Subtype.val = some bytes) := by
  rw [← Option.isSome_map (f := Subtype.val) (x := set? src name force policy extra),selection]
  cases stay <;> cases a : candidate? src name force policy extra false <;> simp_all

private theorem candidate_bytes {c : Result src extra policy} (erase : offer? src extra policy stay = some c)
    (path : (fit? c name force).map Subtype.val = some bytes) :
    (candidate? src name force policy extra stay).map Subtype.val = some bytes := by
  simpa [candidate?,RetiredPath.attached erase] using path

/-- Erasing before choosing a fit retains its exact result whenever that composition succeeds. -/
theorem previous {c : Result src extra policy} (erase : derive? src extra policy = some c)
    (path : (fit? c name force).map Subtype.val = some bytes) :
    (set? src name force policy extra).map Subtype.val = some bytes := by
  cases a : offer? src extra policy false with
  | none =>
    have last : offer? src extra policy true = some c := by simpa [derive?,a] using erase
    exact (sufficient (candidate_bytes last path)).2 (by simp [candidate?,a])
  | some first =>
    have eq : first = c := by simpa [derive?,a] using erase
    exact (sufficient (candidate_bytes (a.trans (congrArg some eq)) path)).2 (by simp)

/-- Independent original resources predict the public path result for either elected placement. -/
theorem from_source {o : Source src} (source : source? src stay = some o)
    (storage : o.storage? policy = some external) (available : o.available extra policy external)
    (found : Section.Scope.lookup? (o.s.rows,o.labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings))
    (chosen : o.s.rows[o.old.root.named.info]? = some link)
    (facts : DedicatedPathRoots.Facts o.old o.s o.t o.labels strings link)
    (bounds : ∀ a ∈ PathTransport.payloads o.old, a.stop ≤ src.size)
    (kept : preserves src (PathTransport.payloads o.old) (o.writes policy))
    (before : Addition.agreedPath? src = some old) (change : old ≠ name)
    (here : NeededRead.values o.old.rows (Addition.pathSelection force).tag = [i])
    (other : NeededRead.values o.old.rows (Addition.pathSelection (!force)).tag = [])
    (names : (Addition.pathSelection force).read o.old = some [[old],[old],[old]]) :
    let b := emit src (o.writes policy)
    ∀ {mid : Removal.Original b} {s : PathFitting.Slot b name} {spans va len sons},
      Removal.original? b = some mid →
      PathFitting.acquire? b mid (Addition.pathSelection force).tag name = some s →
      Addition.enrolled? mid mid.rows s.writes true false = some spans →
      OriginalFitting.Geometry force mid s spans va len sons → OriginalFitting.NoteFrame b s.writes →
      ((∀ a ∈ extra, a.stop ≤ b.size) ∧ preserves b extra s.writes) →
      (candidate? src name force policy extra stay).map Subtype.val = some (emit b s.writes) ∧
        (set? src name force policy extra).isSome := by
  intro b mid s spans va len sons orig slot enrolled geometry notes paid
  let c := o.result available
  have root : (roots? c).isSome := by
    unfold roots?
    refine DedicatedPathRoots.fromRows?_some c.sufficient.1 o.ls _ ?_ ?_ ?_ found chosen facts bounds kept
    · simp [OriginalTable.scheduled,c,Source.result,Result.plan,Source.plan,Source.writes]
    · simp [has,c,Source.result,Result.plan,Source.plan]
    · simp [has,c,Source.result,Result.plan,Source.plan]
  have offer := SharedRealization.from_source source storage available
  have pick := RetiredPath.from_source c.source.read c.fresh root (fun _ mem => c.clears mem) (fun _ mem => c.extra_kept mem)
    before change here other names orig slot enrolled geometry notes paid
  have branch := candidate_bytes offer pick
  exact ⟨branch,(sufficient branch).1⟩

end SharedPath
