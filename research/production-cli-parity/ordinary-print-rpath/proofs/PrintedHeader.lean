import HeaderGeometry
import CommonObserved
import Patchelf.Elf.PrintedRunpath

namespace Patchelf.Elf.ClassView.PrintPath
open StoredNeeded StoredRunpath

private theorem active_extend {atRow : Nat → Row} {i a b : Nat} {rows : List Row}
    (seen : active atRow i a = .ok rows) (bound : a ≤ b) : active atRow i b = .ok rows := by
  induction a generalizing i b rows with
  | zero => cases seen
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [active] at seen ⊢
      split at seen <;> rename_i test
      · simp [test,seen]
      · simp only [test]
        cases read : active atRow (i+1) a with
        | error msg => simp [read,Functor.map,Except.map] at seen
        | ok tail => simpa only [ih read (Nat.le_of_succ_le_succ bound),read] using seen

private theorem need_true {b : Bool} (ok : need b what = .ok x) : b = true := by
  cases b <;> simp_all [need]

theorem header_program {src h ss} (run : (header src.size).run src = .ok (h,ss)) :
    ∃ ts i, (tables src.size).run src = .ok ((h.v,h.program,h.sectionRow),ts) ∧
      h.v.format.wide = true ∧ uniqueIndex h.v.segments (·.kind == 2) "runtime DYNAMIC" = .ok i ∧
      h.v.backingWith src.size h.program (h.program i .address) (h.program i .fileSize) = .ok h.runtime ∧
      (h.runtime.pos == h.program i .offset) = true ∧
      (h.runtime.len % h.v.format.dynamic.size == 0) = true := by
  unfold header at run
  rw [bind_read] at run
  obtain ⟨⟨v,p,s⟩,ts,tail,tabs,rest,_⟩ := run
  simp only [bind_read,lift_read,guardQ,Pure.pure,give] at rest
  obtain ⟨machine,_,_,_,⟨_,_,_,profile,⟨i,_,_,choice,⟨tab,_,_,mapping,
    ⟨_,_,_,origin,⟨_,_,_,stride,⟨di,_,_,_,more,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := rest
  cases hd : v.sections[di]? with
  | none => simp [hd,fail] at more
  | some dyn =>
    simp only [hd,bind_read,lift_read] at more
    obtain ⟨_,_,_,_,after,_⟩ := more
    cases hp : v.sections[dyn.link]? with
    | none => simp [hp,fail] at after
    | some pool =>
      simp [hp] at after
      rw [←after.1]
      refine ⟨ts,i,tabs,?_,choice.1,mapping.1,?_,?_⟩
      · have wide := need_true profile.1
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wide).1).1).1
      · exact need_true origin.1
      · exact need_true stride.1

theorem rows_runtime {src h ss rows} (root : (header src.size).run src = .ok (h,ss))
    (seen : h.rows src = .ok rows) : runtimeRows src h.v.format h.runtime = .ok rows := by
  obtain ⟨_,_,_,_,_,_,_,stride⟩ := header_program root
  have origin := (header_geometry_origin root).2.2.2.2
  have longer := active_extend (atRow := h.row src) (a := h.capacity) seen (Nat.min_le_left (h.runtime.len / h.v.format.dynamic.size) (h.dyn.file.len / h.v.format.dynamic.size))
  simp only [runtimeRows,stride,need,ite_true,bind,Except.bind,pure,Except.pure]
  rw [←origin]
  exact longer

end Patchelf.Elf.ClassView.PrintPath
