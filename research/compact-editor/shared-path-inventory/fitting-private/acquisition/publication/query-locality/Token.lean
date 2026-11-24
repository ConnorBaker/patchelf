import Editor.StringPool
open Editor
namespace Fit.Token

theorem lookup_iff (pool : ByteArray) (i : Nat) (wanted : ByteArray) (clean : 0 ∉ wanted.data) :
    (StringPool.lookup pool i).toOption = some wanted ↔ pool.extract i (i+wanted.size+1) = wanted.push 0 := by
  constructor
  · intro read
    unfold StringPool.lookup at read
    let xs := pool.data.extract i pool.size
    cases hk : xs.findIdx? (· == 0) with
    | none => simp only [xs] at hk; simp [hk,Except.toOption] at read
    | some k =>
      have data : ByteArray.mk (xs.extract 0 k) = wanted := by
        simpa only [xs,hk,Except.toOption,Option.some.injEq] using read
      obtain ⟨bound,zero,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hk
      have sz : wanted.size = k := by rw [←data]; simp [ByteArray.size, Nat.min_eq_left (Nat.le_of_lt bound)]
      have room : i+k+1 ≤ pool.size := by simp only [xs,Array.size_extract,ByteArray.size_data] at bound; omega
      have eq := Array.extract_succ_right (as := xs) (i := 0) (by omega : 0 < k + 1) bound
      rw [beq_iff_eq.mp zero] at eq
      rw [sz]
      apply ByteArray.ext
      simpa only [←data,ByteArray.data_extract,ByteArray.data_push,xs,Array.extract_extract,
        Nat.add_zero,Nat.add_assoc,Nat.min_eq_left (by omega : i+(k+1) ≤ pool.size)] using eq
  · intro bytes
    have bounds := congrArg ByteArray.size bytes
    simp only [ByteArray.size_extract,ByteArray.size_push] at bounds
    have within : i+wanted.size+1 ≤ pool.size := by omega
    let pre := pool.extract 0 i
    let tail := pool.extract (i+wanted.size+1) pool.size
    have width : pre.size = i := by simp only [pre,ByteArray.size_extract,Nat.sub_zero]; omega
    have split : pre ++ wanted.push 0 ++ tail = pool := by
      rw [←bytes]; simp only [pre,tail,ByteArray.extract_append_extract,Nat.zero_min,Nat.max_eq_right (by omega : i ≤ i+wanted.size+1),Nat.max_eq_right within,ByteArray.extract_zero_size]
    have actual := StringPool.retained _ tail (StringPool.allocated pre wanted clean)
    rw [split,width] at actual
    simp only [actual,Except.toOption]
end Fit.Token
