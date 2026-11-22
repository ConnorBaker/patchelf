import Patchelf.Elf.ByteRoundtrip
open Patchelf Elf Elf.Layout Elf.Writer
namespace DynamicStorage

private theorem loop (b : ByteArray) (rs : Array DynEntry) (cap : Nat)
    (rows : ∀ j (h : j<rs.size), Decode.decodeDynEntry b (j*16)=rs[j])
    (fit : rs.size≤cap) (positive : 0<rs.size)
    (last : rs[rs.size-1].tag=.null) (active : ∀ j (h:j<rs.size), rs[j].tag=.null → j=rs.size-1)
    (i : Nat) (hi : i≤rs.size-1) : Decode.decodeDynamicLoop b 0 cap i (rs.extract 0 i)=rs := by
  have inside : i<rs.size := by omega
  rw [Decode.decodeDynamicLoop,dif_neg (by omega)]
  simp only [Nat.zero_add,Layout.dynEntrySize,rows i inside]
  have step : (rs.extract 0 i).push rs[i]=rs.extract 0 (i+1) := by simp [Array.push_extract_getElem inside]
  by_cases endAt : i=rs.size-1
  · subst i;rw [last,step,show rs.size-1+1=rs.size by omega];simp
  · split
    · rename_i stop;exact (endAt (active i inside stop)).elim
    · rw [step];exact loop b rs cap rows fit positive last active (i+1) (by omega)
termination_by rs.size-i

/-- Only the active prefix up to the first NULL is read, even when a declaration
    exposes additional full or partial DYNAMIC rows containing arbitrary bytes. -/
theorem activePrefix (b : ByteArray) (rs : Array DynEntry) (cap : Nat) (fit : rs.size≤cap)
    (bytes : b.extract 0 (rs.size*16)=writeArray DynEntry.write rs)
    (positive : 0<rs.size) (last : rs[rs.size-1].tag=.null)
    (active : ∀ j (h:j<rs.size), rs[j].tag=.null → j=rs.size-1) :
    Decode.decodeDynamic b 0 cap=rs := by
  have size := writeArray_size_of_uniform _ _ DynEntry.write_size rs
  change (writeArray DynEntry.write rs).size=rs.size*16 at size
  have len := congrArg ByteArray.size bytes
  simp only [ByteArray.size_extract,Nat.sub_zero,size] at len
  have rows (j : Nat) (hj : j<rs.size) : Decode.decodeDynEntry b (j*16)=rs[j] := by
    have small : j*16+16≤rs.size*16 := by omega
    have cell := congrArg (fun a : ByteArray => a.extract (j*16) (j*16+16)) bytes
    simp only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left small] at cell
    rw [decodeDynEntry_eq_slice _ _ (by change j*16+16≤_; omega)]
    rw [cell,←decodeDynEntry_eq_slice _ _ (by change j*16+16≤_;omega)]
    exact decodeDynEntry_writeArray_at_index rs j hj
  simpa [Decode.decodeDynamic] using loop b rs cap rows fit positive last active 0 (by omega)
end DynamicStorage
#print axioms DynamicStorage.activePrefix
