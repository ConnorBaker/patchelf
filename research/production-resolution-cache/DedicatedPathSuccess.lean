import DedicatedPath
import RetiredPathSuccess

namespace DedicatedPath
open Editor Editor.Header ElfTheory DedicatedSource DedicatedRealization
open private fromE start acquire has from DedicatedResources

private theorem decoded {e : Except String α} (h : e = .ok v) : fromE e = some ⟨v,h⟩ := by cases h; rfl

/-- Independent directory and payload facts qualify the two-stage path reader. -/
private theorem roots {o : Source src} {p : ResidualFile.Plan} (room : p.room src)
    (sec : acquire src o.meaning false = some o.s) (pg : acquire src o.meaning true = some o.t)
    (secPaid : o.s.scheduled p) (pgPaid : o.t.scheduled p)
    (resources : OriginalInputs src p o.meaning o.s o.t o.labels)
    (found : Section.Scope.lookup? (o.s.rows,o.labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings))
    (chosen : o.s.rows[o.old.root.named.info]? = some link)
    (facts : DedicatedPathRoots.Facts o.old o.s o.t o.labels strings link)
    (bounds : ∀ a ∈ PathTransport.payloads o.old, a.stop ≤ src.size)
    (kept : preserves src (PathTransport.payloads o.old) p.writes) :
    (DedicatedPathRoots.receipt? o.old o.meaning p room).isSome := by
  simp [DedicatedPathRoots.receipt?,sec,pg,decoded o.ls,pgPaid]
  exact DedicatedPathRoots.fromRows?_some room o.ls _ secPaid resources.1 resources.2.2.2.1 found chosen facts bounds kept

/-- On an original admitted by the occurrence, directory and capacity readers,
    a same-mode change with a fitting slot on its exact intermediate succeeds.
    The returned subtype carries every final path, residual and zero-byte law. -/
theorem from_source {o : Source src} (source : source? src = some o)
    (storage : o.storage? policy = some external) (available : o.available [] policy external)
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
      (set? src name force policy).map Subtype.val = some (emit b s.writes) := by
  intro b mid s spans va len sons orig slot enrolled geometry notes
  obtain ⟨sec,pg,original⟩ := o.elected
  have sched : o.s.scheduled (o.plan [] policy external) ∧ o.t.scheduled (o.plan [] policy external) := by
    simp [OriginalTable.scheduled,Source.plan,Source.writes]
  have root := roots available.1 sec pg sched.1 sched.2 available.2 found chosen facts bounds kept
  have first := DedicatedRealization.from_source source storage available
  let c := o.result available
  have pick := RetiredPath.from_source c.read c.fresh root (fun _ mem => c.clears mem)
    (show ∀ a ∈ ([] : List Area), a.bytes c.out = a.bytes src by simp)
    before change here other names orig slot enrolled geometry notes (by simp [preserves])
  simpa [set?,RetiredPath.attached first,original,c,b,Source.result,Result.out,Source.plan] using pick

end DedicatedPath
