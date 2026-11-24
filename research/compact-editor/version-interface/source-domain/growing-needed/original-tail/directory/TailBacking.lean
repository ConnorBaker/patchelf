import TableTraverse
open Editor Header Dynamic
open private backing mapped unique require from Editor.Dynamic
namespace TableTransport

/-- Extend the elected origin-zero LOAD across the new pool. All other original
LOADs miss the new extent; exactly one original directory row has its base. -/
theorem backingFrom (ps : Array Entry) (l s : Entry) (n : Nat)
    (origin : l.file.pos = 0) (va : l.va = 0) (kind : l.kind = 1) (nonempty : 0 < n)
    (one : ps.toList.filter (fun e => e.base == l.base) = [l])
    (others : ∀ e ∈ ps.toList, e.base ≠ l.base → e.kind = 1 →
      (Area.mk l.file.stop n).overlaps ⟨e.va,e.extent⟩ = false) :
    backing (ps.map (grow l s n true)) (TypedRows.relocate s l.file.stop l.file.stop n) =
      .ok (TypedRows.enlarge l (l.file.stop+n)) := by
  let p := l.file.stop
  let new := grow l s n true
  let overlap := fun (e : Entry) => e.kind == 1 && (Area.mk p n).overlaps ⟨e.va,e.extent⟩
  have chosen : ps.toList.filter (overlap ∘ new) = [l] := by
    rw [←one]
    apply List.filter_congr
    intro e he
    by_cases h : e.base = l.base
    · have eq : e = l := by
        have : e ∈ ps.toList.filter (fun e => e.base == l.base) := List.mem_filter.mpr ⟨he,by simp [h]⟩
        simpa [one] using this
      subst e
      simp [overlap,new,grow,TypedRows.enlarge,kind,va,p,Area.overlaps,Area.stop,nonempty]; omega
    · have away : (e.base == l.base) = false := beq_eq_false_iff_ne.mpr h
      by_cases k : e.kind = 1
      · simp [overlap,new,grow,away,k,p,others e he h k]
      · simp [overlap,new,grow,away,beq_eq_false_iff_ne.mpr k]
  have hit : (ps.map new).toList.filter overlap = [TypedRows.enlarge l (p+n)] := by
    simp [Array.toList_map,List.filter_map,chosen,new,grow,p]
  change backing (ps.map new) (TypedRows.relocate s p p n) = _
  simp only [backing,mapped,TypedRows.relocate]
  change ((unique ((ps.map new).toList.filter overlap) _ >>= _) >>= _) = _
  rw [hit]
  simp [unique,require,TypedRows.enlarge,Area.covers,p,Area.stop,origin,va,bind,Except.bind,pure,Except.pure]

/-- Check only the original LOADs and geometry. -/
def mapping (ps : Array Entry) (l s : Entry) (n : Nat) :
    Option (PLift (backing (ps.map (grow l s n true)) (TypedRows.relocate s l.file.stop l.file.stop n) =
      .ok (TypedRows.enlarge l (l.file.stop+n)))) := do
  let ⟨pos,va,kind,sz,one,apart⟩ ← FileReading.verified (l.file.pos = 0 ∧ l.va = 0 ∧ l.kind = 1 ∧ 0 < n ∧
    ps.toList.filter (fun e => e.base == l.base) = [l] ∧ ∀ e ∈ ps.toList, e.base ≠ l.base → e.kind = 1 →
    (Area.mk l.file.stop n).overlaps ⟨e.va,e.extent⟩ = false)
  return ⟨backingFrom ps l s n pos va kind sz one apart⟩

end TableTransport
