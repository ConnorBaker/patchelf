import SharedPath
import RetiredPathSuccess

namespace SharedPath
open Editor Editor.Header ElfTheory DedicatedSource SharedRealization
open private has from DedicatedResources

/-- Independent original resources predict the public path result for either elected placement. -/
theorem from_source {o : Source src} (source : source? src stay = some o)
    (storage : o.storage? policy = some external) (available : o.available extra policy external)
    (prior : stay = true → NoOffer src extra policy false)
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
      (set? src name force policy extra).map Subtype.val = some (emit b s.writes) := by
  intro b mid s spans va len sons orig slot enrolled geometry notes paid
  let c := o.result available
  have root : (roots? c).isSome := by
    unfold roots?
    refine DedicatedPathRoots.fromRows?_some c.sufficient.1 o.ls _ ?_ ?_ ?_ found chosen facts bounds kept
    · simp [OriginalTable.scheduled,c,Source.result,Result.plan,Source.plan,Source.writes]
    · simp [has,c,Source.result,Result.plan,Source.plan]
    · simp [has,c,Source.result,Result.plan,Source.plan]
  have first := selected_source source storage available prior
  have pick := RetiredPath.from_source c.source.read c.fresh root (fun _ mem => c.clears mem) (fun _ mem => c.extra_kept mem)
    before change here other names orig slot enrolled geometry notes paid
  simpa [set?,RetiredPath.attached first,c,b,Source.result,Result.out,Result.plan,Source.plan] using pick

end SharedPath
