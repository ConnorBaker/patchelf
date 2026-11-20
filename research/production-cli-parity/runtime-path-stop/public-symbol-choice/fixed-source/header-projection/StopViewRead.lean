import RuntimeStopProof
import TracedView
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded

theorem header_view (seen : (header src.size).run src = .ok (h,ss)) : view src = .ok h.v := by
  unfold header at seen
  rw [bind_read] at seen
  obtain ⟨⟨v,p,sh⟩,ts,tail,raw,rest,_⟩ := seen
  have original := traced_view raw
  simp only [bind_read,lift_read,guardQ,Pure.pure,give] at rest
  iterate 5 (obtain ⟨_,_,_,_,rest,_⟩ := rest)
  obtain ⟨di,_,_,_,more,_⟩ := rest
  cases hd : v.sections[di]? with
  | none => simp [hd,fail] at more
  | some dyn =>
    simp only [hd,bind_read,lift_read] at more
    obtain ⟨_,_,_,_,after,_⟩ := more
    cases hp : v.sections[dyn.link]? with
    | none => simp [hp,fail] at after
    | some pool =>
      simp [hp,bind_read,lift_read] at after
      obtain ⟨_,_,_,_,⟨rfl,_⟩,_⟩ := after
      exact original

theorem read_view (seen : read src = .ok r) : view src = .ok r.head.v :=
  header_view (read_parts seen).1

theorem view_after (reading : read src = .ok r) (safe : Licensed src (r.words src) (r.frame src)) :
    view (emit src (r.words src)) = .ok r.head.v := by
  apply header_view (ss := r.trace)
  simpa only [emit_size] using (header src.size).replay (read_parts reading).1 (fun s hs =>
    emit_read safe (s := s) (by simp [Read.frame,hs]))
end Patchelf.Elf.ClassView.RuntimePathStop
