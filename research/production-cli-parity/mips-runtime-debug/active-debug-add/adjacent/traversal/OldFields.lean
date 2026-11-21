import MipsRowScan
namespace Patchelf.Elf.ClassView.DebugCapacityProof
theorem originalFields (f : Format) (src : ByteArray) (s : Span) (old : Array (Nat × Nat))
    (ok : f.rows src s = .ok old)
    (inside : s.within src.size) (whole : s.len % f.dynamic.size = 0)
    (room : old.size < s.len / f.dynamic.size)
    (last : f.field src f.dynamic (s.pos+old.size*f.dynamic.size) .tag = 0) :
    ∀ i : Fin old.size, old[i].1 ≠ 0 ∧
      f.field src f.dynamic (s.pos+i.val*f.dynamic.size) .tag = old[i].1 ∧
      f.field src f.dynamic (s.pos+i.val*f.dynamic.size) .value = old[i].2 := by
  let row := fun i => (f.field src f.dynamic (s.pos+i*f.dynamic.size) .tag,
    f.field src f.dynamic (s.pos+i*f.dynamic.size) .value)
  let stop := fun i => (row i).1 = 0
  have least (n : Nat) (hn : stop n) : ∃ k, k ≤ n ∧ stop k ∧ ∀ i < k, ¬stop i := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases earlier : ∃ j < n, stop j
      · obtain ⟨j,hj,seen⟩ := earlier
        obtain ⟨k,hk,sk,ns⟩ := ih j hj seen
        exact ⟨k,by omega,sk,ns⟩
      · exact ⟨n,by omega,hn,fun i hi found => earlier ⟨i,hi,found⟩⟩
  obtain ⟨k,bound,finalTag,ne⟩ := least old.size last
  let front := Array.ofFn fun i : Fin k => row i.val
  have read : f.rows src s = .ok front := by
    apply CompactProof.decode_rows _ _ _ _ inside whole
    · simpa [front] using Nat.lt_of_le_of_lt bound room
    · intro i
      have h : i.val < k := by simpa [front] using i.isLt
      simpa [front,row,stop] using ne i.val h
    · simpa [front] using finalTag
  have same := Except.ok.inj (ok.symm.trans read)
  subst old
  intro i
  have h : i.val < k := by simpa [front] using i.isLt
  simpa [front,row,stop] using ne i.val h
end Patchelf.Elf.ClassView.DebugCapacityProof
