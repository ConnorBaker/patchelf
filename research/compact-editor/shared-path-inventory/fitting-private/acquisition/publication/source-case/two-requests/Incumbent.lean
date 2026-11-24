import Editor.StringPool
namespace Editor.StringPool

theorem incumbent_iff {pool old new : ByteArray} {i : Nat}
    (original : lookup pool i = .ok old) (clean : 0 ∉ new.data) :
    let c := internAt pool i new clean
    lookup c.bytes i = .ok old ∧ lookup c.bytes c.index = .ok new ∧
      (c.index = i ↔ old = new) := by
  let c := internAt pool i new clean
  obtain ⟨tail, eqn⟩ := c.grows
  have kept : lookup c.bytes i = .ok old := eqn ▸ retained pool tail original
  refine ⟨kept, c.reads, fun h => ?_, fun h => ?_⟩
  · exact Except.ok.inj (kept.symm.trans (h ▸ c.reads))
  · subst new
    exact congrArg Choice.index (internAt_of_read clean original)

end Editor.StringPool
