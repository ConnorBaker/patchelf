import SpanLayout
open Editor Header Versions Acquisition VersionOptic
namespace VersionPermission
set_option linter.unusedSimpArgs false

private theorem readSites (b : ByteArray) (t : Area → Bool) (f : Format) (ss : List (Named Unit))
    (fits : ∀ s ∈ ss, s.2.1 + 4 ≤ b.size) :
    inspect b t (ss.mapM (fun s => do return (s.1,s.2.1,←field f s.2.1 4))) =
      some (ss.all (has t),ss.map (valueAt (value b f))) := by
  let g (s : Named Unit) : Reading (Named Nat) := do return (s.1,s.2.1,←field f s.2.1 4)
  have loop (xs : List (Named Unit)) (acc : List (Named Nat)) (h : ∀ s ∈ xs, s.2.1+4 ≤ b.size) :
      inspect b t (List.mapM.loop g xs acc) = some (xs.all (has t),acc.reverse++xs.map (valueAt (value b f))) := by
    induction xs generalizing acc with
    | nil => simp [List.mapM.loop,pureSeen]
    | cons x xs ih =>
      simp only [List.mapM.loop,bindSeen,g,fieldSeen _ _ _ _ (h x List.mem_cons_self),pureSeen,next,weight,
        Option.bind_some,Option.map_some,Bool.and_true]
      rw [ih _ (fun s hs => h s (List.mem_cons_of_mem _ hs))]
      simp [valueAt,value,has]
  change inspect _ _ (List.mapM.loop g ss []) = _
  simpa using loop ss [] fits

/-- All successful acquisitions see the same set of intervals for any predicate
    on one interval. The optional summary intentionally discards failed traces. -/
theorem same (b : ByteArray) (test : Area → Bool) (f : Format) (pos size n : Nat) (d : Bool) :
    inspect b test (LegacyVersions.wordQuery f b.size pos size n d) =
      inspect b test (wordQuery f b.size pos size n d) := by
  rw [←versions_compat,interleaved]
  unfold wordQuery
  simp only [bindSeen]
  cases h : inspect b test (sites f b.size pos size n d) with
  | none => rfl
  | some z =>
    obtain ⟨w,ss⟩ := z
    have actual : (sites f b.size pos size n d).run.run b = .ok ss := by
      cases hs : (sites f b.size pos size n d).run.run b <;> simp_all [inspect,eval,Except.toOption]
    have room : pos+size ≤ b.size := by
      by_cases bad : pos+size > b.size
      · have eq : eval b (sites f b.size pos size n d) = .error "version section exceeds file" := by
          simp only [sites,layout,bad,ite_true,evalBind,evalThrow]; rfl
        change eval b _ = _ at actual
        rw [eq] at actual; contradiction
      · omega
    have fits : ∀ s ∈ ss, s.2.1+4 ≤ b.size := fun s hs => Nat.le_trans (bounded actual s hs) room
    simp only [next,Option.bind_some,readSites _ _ _ _ fits,weight,scored,Option.map_some]

theorem allOnSuccess (b : ByteArray) (test : Area → Bool) (f : Format) (p size n : Nat) (d : Bool)
    (ok : (LegacyVersions.wordQuery f b.size p size n d).run.run b = .ok v) :
    ((LegacyVersions.wordQuery f b.size p size n d).run.spans b).all test =
      ((wordQuery f b.size p size n d).run.spans b).all test := by
  have h := same b test f p size n d
  have fresh := (file_versions_compat b f p size n d).trans ok
  simpa [inspect,eval,ok,fresh,Except.toOption] using h

theorem permits (b : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (d : Bool)
    (ok : (LegacyVersions.wordQuery f b.size p size n d).run.run b = .ok v) :
    Fit.Local.permits (LegacyVersions.wordQuery f b.size p size n d).run b ws =
      Fit.Local.permits (wordQuery f b.size p size n d).run b ws := by
  unfold Fit.Local.permits preserves
  congr 1
  · apply List.all_congr rfl; intro w
    exact allOnSuccess _ _ _ _ _ _ _ ok
  · exact allOnSuccess _ _ _ _ _ _ _ ok
end VersionPermission
#print axioms VersionPermission.permits
