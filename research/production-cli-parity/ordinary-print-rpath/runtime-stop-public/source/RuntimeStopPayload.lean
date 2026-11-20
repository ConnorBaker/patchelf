import RuntimeStopProof
import TracedView
import OSPathFrame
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

theorem payloads_ready (seen : read src = .ok r) (licensed : Licensed src (r.words src) (r.frame src)) :
    ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src (r.words src)) = .ok b ∧
      (a == b) = true ∧ (b == a) = true := by
  have h := (read_parts seen).1
  have next : (header (emit src (r.words src)).size).run (emit src (r.words src)) = .ok (r.head,r.trace) := by
    simpa only [emit_size] using (header src.size).replay h (fun q mem => emit_read licensed
      (s:=q) (by simp [Read.frame,mem]))
  apply StoredRunpath.payloads_frame r.head.v _ _ (header_view h) (header_view next)
  refine ⟨licensed.1,fun span mem => licensed.2 span ?_⟩
  obtain ⟨p,os,rfl⟩ := List.mem_map.mp mem
  obtain ⟨member,selected⟩ := List.mem_filter.mp os
  have low : 0x60000000 ≤ p.kind := by
    simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp selected).1).1).1
  have relro : p.kind ≠ 0x6474e552 := by simpa using (Bool.and_eq_true_iff.mp selected).2
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨member,by simp; omega⟩,rfl⟩
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.payloads_ready
