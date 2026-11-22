import HashFrame
import HashSource
import CountSupports
import RolesLight
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredMeaning DirectRelocations HashFrame

private def asSum : Except String Nat → Sum String Nat
  | .error e => .inl e
  | .ok a => .inr a

private theorem fromSum (a b : Except String Nat) (h : asSum a = asSum b) : a = b := by
  cases a <;> cases b <;> simp_all [asSum]

private def atSuccess {P : Nat → Prop} (x : Except String Nat)
    (work : (i : Nat) → Except String (PLift (P i))) :
    Except String (PLift (∀ i, x = .ok i → P i)) :=
  match x with
  | .error _ => pure ⟨by simp⟩
  | .ok a => (fun h => ⟨by intro i eq; cases eq; exact h.down⟩) <$> work a

def countsForRows (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (r q : DirectRelocations.Rows) :
    Except String (PLift (v.runtimeNameCounts64 (emit src ws) layers q =
      v.runtimeNameCounts64 src layers r)) := do
  let m := v.format.header.locate .machine 0
  let ⟨safe⟩ ← OrdinaryNames.demand (Licensed src ws [m]) "changed count architecture selector"
  have mach := m.read_congr (emit_read safe (s := m) (by simp)) (safe.2 m (by simp)).1 (emit_size ..)
    v.format m.pos m.len (Nat.le_refl _) (Nat.le_refl _)
  let ⟨pack⟩ ← OrdinaryNames.demand (unsupported r = unsupported q) "relocation encoding selectors changed"
  let ⟨present⟩ ← OrdinaryNames.demand (([4,0x6ffffef5,23,0x6ffffff0] : List Nat).all (fun k => decide (r.any (·.1 == k) = q.any (·.1 == k))) = true)
    "runtime count tag set changed"
  let ⟨select⟩ ← OrdinaryNames.demand (([4,0x6ffffef5,20] : List Nat).all (fun k => decide (asSum (selected r k) = asSum (selected q k))) = true)
    "runtime count tag values changed"
  let ⟨ctags⟩ ← OrdinaryNames.demand (∀ k ∈ tags, q.filter (·.1 == k) = r.filter (·.1 == k))
    "relocation tag values changed"
  let ⟨wire⟩ ← coverWindows v src ws layers (selectedWindows r)
  let limit := src.size/v.format.symbol.size
  let ⟨sys⟩ ← atSuccess (selected r 4) (fun a => stableSysV v src ws layers a limit)
  let ⟨gnu⟩ ← atSuccess (selected r 0x6ffffef5) (fun a => stableGNU v src ws layers a limit v.format.word)
  return ⟨(counts_congr v src (emit src ws) layers r q (emit_size ..).symm mach.symm pack (fun k hk => of_decide_eq_true (List.all_eq_true.mp present k hk))
    (fun k hk => fromSum _ _ (of_decide_eq_true (List.all_eq_true.mp select k hk))) (fun a ha => by
      obtain ⟨h,out,old,table⟩ := sys a ha
      exact ⟨old.trans out.symm, fun p hp => (Except.ok.inj (hp.symm.trans old)) ▸ table.symm⟩)
    (fun a ha => (gnu a ha).symm)
    (RuntimePathStop.observe_eq v src (emit src ws) (some layers) r q (relaProjection (r.any (·.1 == 0x6ffffff0)))
      (fun k hk => by unfold coord; rw [ctags k hk]) (fun a n h => wire (a,n) (selected_mem h)))).symm⟩

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.countsForRows
