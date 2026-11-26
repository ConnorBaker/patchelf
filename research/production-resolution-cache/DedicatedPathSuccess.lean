import DedicatedPath

namespace DedicatedPath
open Editor Editor.Header ElfTheory DedicatedSource DedicatedRealization
open private fromE start acquire has from DedicatedResources

private theorem decoded {e : Except String α} (h : e = .ok v) : fromE e = some ⟨v,h⟩ := by cases h; rfl

private theorem attached {q : Option α} (h : q = some x) : q.attach = some ⟨x,h⟩ := Option.attach_eq_some _ _

/-- The fitting reader selects this slot from the intermediate's byte permissions. -/
private theorem fitting {b name : ByteArray} {force : Bool} {o : Removal.Original b}
    {s : PathFitting.Slot b name} (original : Removal.original? b = some o)
    (slot : PathFitting.acquire? b o (Addition.pathSelection force).tag name = some s)
    (seen : Addition.enrolled? o o.rows s.writes true false = some spans)
    (geometry : OriginalFitting.Geometry force o s spans va len sons) (notes : OriginalFitting.NoteFrame b s.writes) :
    ∃ fit, OriginalFitting.source? b name force = some fit ∧ fit.val = s := by
  have ⟨vs,ls,_,_,_,_,_,_,_,_,_,_,ss,_⟩ := geometry
  simp [OriginalFitting.source?,original,attached slot,attached seen,vs,ls,ss]
  exact ⟨⟨geometry,notes⟩,OriginalFitting.fittingSource slot seen notes geometry⟩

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
  have paid := resources.1
  have pool := resources.2.2.2.1
  simp [DedicatedPathRoots.receipt?,sec,pg,decoded o.ls,decoded found,attached chosen,secPaid,pgPaid,paid,pool,kept]
  exact ⟨facts,bounds⟩

private theorem run {c : Result src [] policy} {o : Removal.Original src}
    (first : derive? src [] policy = some c) (original : Removal.original? src = some o)
    (rooted : (DedicatedPathRoots.receipt? o c.meaning c.plan c.sufficient.1).isSome)
    (before : Addition.agreedPath? src = some old) (change : old ≠ name)
    (here : NeededRead.values o.rows (Addition.pathSelection force).tag = [i])
    (other : NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [])
    (names : (Addition.pathSelection force).read o = some [[old],[old],[old]])
    {f : {s : PathFitting.Slot c.out name // Addition.FittingSource force s}}
    (fit : OriginalFitting.source? c.out name force = some f) :
    (set? src name force policy).map Subtype.val = some (emit c.out f.val.writes) := by
  obtain ⟨⟨reads⟩,read⟩ := Option.isSome_iff_exists.mp rooted
  simp [set?,attached first,original,PathTransport.fittedAt?,attached before,read,here,fit,change,other,names]
  rfl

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
  obtain ⟨fit,selected,equal⟩ := fitting orig slot enrolled geometry notes
  obtain ⟨sec,pg,original⟩ := o.elected
  have sched : o.s.scheduled (o.plan [] policy external) ∧ o.t.scheduled (o.plan [] policy external) := by
    simp [OriginalTable.scheduled,Source.plan,Source.writes]
  have root := roots available.1 sec pg sched.1 sched.2 available.2 found chosen facts bounds kept
  have first := DedicatedRealization.from_source source storage available
  exact (run first original root before change here other names selected).trans
    (congrArg (fun q : PathFitting.Slot b name => some (emit b q.writes)) equal)

end DedicatedPath
