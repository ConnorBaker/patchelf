import FileByte
namespace FileByte

/-- The search tests precisely the in-bounds physical slices of the emitted file. -/
theorem literal {file key : ByteArray} :
    contains file.data key.data = true ↔ ∃ s, s + key.size ≤ file.size ∧ file.extract s (s+key.size) = key := by
  simp only [contains,starts,window,List.any_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
  change (∃ s, s < file.size+1-key.size ∧ ∀ j < key.size, file.data[s+j]? = key.data[j]?) ↔ _
  constructor
  · rintro ⟨s,fit,bytes⟩
    refine ⟨s,by omega,ByteArray.ext_getElem (by simp [ByteArray.size_extract]; omega) ?_⟩
    intro j hj hk
    have h := bytes j hk
    have inFile : s+j < file.data.size := by change _ < file.size; omega
    have hk' : j < key.data.size := hk
    rw [getElem?_pos file.data (s+j) inFile,getElem?_pos key.data j hk'] at h
    have e := Option.some.inj h
    simpa only [ByteArray.getElem_extract] using e
  · rintro ⟨s,fit,h⟩
    refine ⟨s,by omega,fun j hj => ?_⟩
    have inFile : s+j < file.size := by omega
    have hs : j < (file.extract s (s+key.size)).size := by rw [h]; exact hj
    have eq := congrArg (fun a : ByteArray => a[j]?) h
    dsimp only at eq
    rw [getElem?_pos (file.extract s (s+key.size)) j hs,getElem?_pos key j hj] at eq
    have e : file.data[s+j] = key.data[j] := by simpa only [Option.some.injEq,ByteArray.getElem_extract] using eq
    have hf : s+j < file.data.size := inFile
    have hk : j < key.data.size := hj
    rw [getElem?_pos file.data (s+j) hf,getElem?_pos key.data j hk]
    exact congrArg some e

/-- At any file offset, the two retained 31-byte fragments force one full hash
    for every value permitted by the original 0xbf reading. -/
theorem shifted {file key : Bytes} (s : Nat) (len : key.size = 32) (fit : s+63 ≤ file.size)
    (first : key[0]? = some 115) (last : key[31]? = some 51)
    (left : ∀ j < 31, file[s+j]? = key[j]?)
    (right : ∀ j, 0 < j → j < 32 → file[s+31+j]? = key[j]?)
    (center : file[s+31]? = some b) (keep : b &&& 191 = 51) :
    (window file key s = true ∨ window file key (s+31) = true) ∧ contains file key = true := by
  have located : window file key s = true ∨ window file key (s+31) = true := by
    have all (x y : Fin 16) :
        let n := (x.val*16+y.val).toUInt8
        n &&& 191 = 51 → n=51 ∨ n=115 := by decide +revert
    have bound : b.toNat < 256 := b.toNat_lt_size
    have eq : ((b.toNat / 16) * 16 + b.toNat % 16).toUInt8 = b := by
      rw [Nat.div_add_mod' b.toNat 16]; simp
    have two := all ⟨b.toNat/16,by omega⟩ ⟨b.toNat%16,by omega⟩
    dsimp only at two
    rw [eq] at two
    simp only [window,List.all_eq_true,List.mem_range,beq_iff_eq,len]
    rcases two keep with small|large
    · left
      intro j hj
      by_cases h : j = 31
      · subst j; simpa [last,small] using center
      · exact left j (by omega)
    · right
      intro j hj
      by_cases h : j = 0
      · subst j; simpa [first,large] using center
      · exact right j (by omega) hj
  refine ⟨located,List.any_eq_true.mpr ?_⟩
  rcases located with h|h
  · exact ⟨s,List.mem_range.mpr (by omega),h⟩
  · exact ⟨s+31,List.mem_range.mpr (by omega),h⟩

end FileByte
#print axioms FileByte.literal
#print axioms FileByte.shifted
