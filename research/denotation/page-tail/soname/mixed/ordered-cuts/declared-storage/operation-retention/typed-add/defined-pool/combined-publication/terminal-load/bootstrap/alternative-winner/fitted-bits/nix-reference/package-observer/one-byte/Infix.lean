import FileByte
namespace FileByte

theorem infix_iff (file key : Bytes) : contains file key = true ↔ key.toList <:+: file.toList := by
  rw [List.infix_iff_getElem?]
  simp only [contains,starts,window,List.any_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    Array.length_toList,Array.getElem?_toList,Array.getElem_toList]
  apply exists_congr
  intro s
  constructor
  · rintro ⟨hs,atKey⟩
    exact ⟨by omega,fun i hi => by simpa [Nat.add_comm i s,hi] using atKey i hi⟩
  · rintro ⟨hs,atKey⟩
    exact ⟨by omega,fun i hi => by simpa [Nat.add_comm i s,hi] using atKey i hi⟩

/-- A single concrete file update realizes the requested masked reading and removes
    every occurrence if and only if the finite selection admits a byte. -/
theorem feasible (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    (solve file.data key.data i old mask).isSome = true ↔ ∃ b,
      b &&& mask = old &&& mask ∧ ¬ key.data.toList <:+: (file.set i b).data.toList := by
  rw [complete]
  change _ ↔ ∃ b, b &&& mask = old &&& mask ∧ ¬ key.data.toList <:+: (file.data.set i b).toList
  simp only [← infix_iff,Bool.not_eq_true]

end FileByte
#print axioms FileByte.infix_iff
