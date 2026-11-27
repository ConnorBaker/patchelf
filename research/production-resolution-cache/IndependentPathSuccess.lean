import IndependentPath

namespace IndependentPath
open Editor Editor.Header ElfTheory IndependentFile

/-- An admissible full offer predicts the exact branch bytes and success of
    the public operation even when an earlier complete offer has different bytes. -/
theorem from_source {o : Source src} (root : roots? src = some g) (inside : Offered g extra v)
    (source : bind? g v = some o) (storage : o.storage? policy = some ex)
    (available : IndependentFile.available o extra policy ex)
    (found : Section.Scope.lookup? (o.s.rows,o.labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings))
    (chosen : o.s.rows[o.old.root.named.info]? = some link)
    (facts : DedicatedPathRoots.Facts o.old o.s o.t o.labels strings link)
    (bounds : ∀ a ∈ PathTransport.payloads o.old, a.stop ≤ src.size)
    (kept : preserves src (PathTransport.payloads o.old) (o.writes policy))
    (before : Addition.agreedPath? src = some old) (change : old ≠ name)
    (here : NeededRead.values o.old.rows (Addition.pathSelection force).tag = [i])
    (other : NeededRead.values o.old.rows (Addition.pathSelection (!force)).tag = [])
    (names : (Addition.pathSelection force).read o.old = some [[old],[old],[old]]) :
    let r : Result src extra policy := ⟨o,ex,available⟩
    ∀ {mid : Removal.Original r.out} {s : PathFitting.Slot r.out name} {spans va len sons},
      Removal.original? r.out = some mid →
      PathFitting.acquire? r.out mid (Addition.pathSelection force).tag name = some s →
      Addition.enrolled? mid mid.rows s.writes true false false = some spans →
      OriginalFitting.Geometry force mid s spans va len sons →
      preserves r.out (r.frame ++ extra) s.writes →
      (candidate? g name force policy extra v).map Subtype.val = some (emit r.out s.writes) ∧
        (set? src name force policy extra).isSome := by
  intro r mid s spans va len sons orig slot enrolled geom paid
  have bounded (a : Area) (m : a ∈ r.frame ++ extra) : a.stop ≤ r.out.size := by
    rcases List.mem_append.mp m with m | m
    · exact r.frame_bounded a m
    have room := r.license.1
    have h := r.plan.from_room room
    rw [show r.out.size = src.size from h.1]
    simp only [ResidualFile.Plan.room,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at room
    exact room.1.2 a (by simp [SharedRealization.Source.plan,m])
  have erased : offer? g extra policy v = some r := by
    simp [offer?,source,storage,r]
    exact available
  have rooted : (r.source.pathRoots? r.license.1).isSome := o.pathRoots?_some available.1 found chosen facts bounds kept
  obtain ⟨⟨reads⟩,rootsEq⟩ := Option.isSome_iff_exists.mp rooted
  obtain ⟨⟨s',license⟩,fit,eq⟩ := OriginalFitting.sourceWith?_slot orig slot enrolled geom (path := false) (by simp)
  change s' = s at eq
  subst s'
  have branch : (candidate? g name force policy extra v).map Subtype.val = some (emit r.out s.writes) := by
    simp only [candidate?,Option.attach_eq_some _ ⟨r,erased⟩,fit?,PathTransport.placement?,
      Option.attach_eq_some _ ⟨old,before⟩,bind,Option.bind_some]
    simp only [rootsEq,Option.bind_some]
    simp [show r.source = o from rfl,here,fit,change,other,names,paid]
    rw [dite_eq_left (And.intro bounded paid)]; rfl
  refine ⟨branch,?_⟩
  simp only [set?,Option.attach_eq_some _ ⟨g,root⟩,bind,Option.bind_some]
  apply choose_sufficient inside
  simpa using (show ((candidate? g name force policy extra v).map Subtype.val).isSome by simp [branch])

end IndependentPath
