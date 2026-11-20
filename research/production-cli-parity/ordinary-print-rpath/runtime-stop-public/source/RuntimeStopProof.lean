import Patchelf.Elf.RuntimePathStop
import Patchelf.Elf.StoredRunpathRemoval
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredRunpath

private theorem bind_success {a : Except String α} {k : α → Except String β}
    (h : (a >>= k) = .ok result) : ∃ x, a = .ok x ∧ k x = .ok result := by
  cases a with
  | error e => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem read_parts (reading : read src = .ok r) :
    (header src.size).run src = .ok (r.head,r.trace) ∧
    r.head.rows src = .ok r.rows ∧ pool r.head src.size r.rows = .ok r.runtimePool ∧
    refStrings (r.head.pool.file.bytes src) (r.rows.filter DynamicRows.retained).toArray = .ok r.linkedRefs ∧
    refStrings (r.runtimePool.bytes src) (r.rows.filter DynamicRows.retained).toArray = .ok r.runtimeRefs := by
  unfold read at reading
  obtain ⟨⟨h,ss⟩,roots,reading⟩ := bind_success reading
  obtain ⟨rows,observed,reading⟩ := bind_success reading
  obtain ⟨runtime,coords,reading⟩ := bind_success reading
  obtain ⟨linked,lr,reading⟩ := bind_success reading
  obtain ⟨refs,rr,reading⟩ := bind_success reading
  cases reading
  exact ⟨roots,observed,coords,lr,rr⟩

theorem pool_filter_paths : pool h size (rows.filter DynamicRows.retained) = pool h size rows := by
  simp only [pool,uniqueValue_filter_paths (by decide : 5 ≠ 15) (by decide : 5 ≠ 29),
    uniqueValue_filter_paths (by decide : 10 ≠ 15) (by decide : 10 ≠ 29)]

theorem Plan.fresh (p : Plan src) :
    read p.output = .ok {p.source with rows := p.source.rows.filter DynamicRows.retained} := by
  obtain ⟨roots,_,coords,linked,runtime⟩ := read_parts p.reading
  have replay := (header src.size).replay roots (by
    intro s hs
    exact emit_read p.licensed (by simp [Read.frame,hs]))
  have lp := emit_read p.licensed (s := p.source.head.pool.file) (by simp [Read.frame])
  have rp := emit_read p.licensed (s := p.source.runtimePool) (by simp [Read.frame])
  have idempotent : (p.source.rows.filter DynamicRows.retained).filter DynamicRows.retained =
      p.source.rows.filter DynamicRows.retained := by simp only [List.filter_filter,Bool.and_self]
  simp [read,Plan.output,emit_size,replay,p.scan.decode p.licensed,pool_filter_paths,
    coords,idempotent,lp,rp,linked,runtime,Bind.bind,Except.bind,Pure.pure,Except.pure]
end Patchelf.Elf.ClassView.RuntimePathStop
