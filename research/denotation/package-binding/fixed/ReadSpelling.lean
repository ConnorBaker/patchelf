import FixedSpelling
open Editor Header
namespace FixedSpelling

private theorem read_window (pool name : ByteArray) (i : Nat) (clean : 0 ∉ name.data)
    (room : i + (name.push 0).size ≤ pool.size)
    (window : pool.extract i (i + (name.push 0).size) = name.push 0) :
    StringPool.lookup pool i = .ok name := by
  let pre := pool.extract 0 i
  let post := pool.extract (i + (name.push 0).size) pool.size
  have eq : (pre ++ name.push 0) ++ post = pool := by
    rw [← window]
    simp [pre,post,ByteArray.extract_append_extract]
  have width : pre.size = i := by simp [pre,ByteArray.size_extract,Nat.min_eq_left (by omega : i ≤ pool.size)]
  simpa only [eq,width] using StringPool.retained _ post (StringPool.allocated pre name clean)

/-- A demand contributes every byte of its spelling and its terminator to the original cells.
All compatible aliases may contribute additional demands at the very same addresses. -/
theorem lookup_install (src name : ByteArray) (cells : Cells) (pool : Area) (i : Nat)
    (fits : Compatible src cells)
    (room : i + (name.push 0).size ≤ pool.len) (clean : 0 ∉ name.data)
    (enrolled : ((name.push 0).data.toList.mapIdx fun k byte => (pool.pos + i + k,byte)) ⊆ cells) :
    StringPool.lookup (pool.bytes (install src cells)) i = .ok name := by
  let out := install src cells
  let word := name.push 0
  change (word.data.toList.mapIdx fun k byte => (pool.pos+i+k,byte)) ⊆ cells at enrolled
  have address (k : Nat) (hk : k < word.size) : (pool.pos+i+k,word[k]) ∈ cells :=
    enrolled (List.mem_mapIdx.mpr ⟨k,by simpa using hk,by simp [ByteArray.getElem_eq_getElem_data]⟩)
  have same := install_spec src cells fits
  have last := (fits _ (address name.size (by simp [word]))).1
  change pool.pos+i+name.size < src.size at last
  have enough : i+word.size ≤ (pool.bytes out).size := by
    simp only [Area.bytes,Area.stop,ByteArray.size_extract,out,same.1,word,ByteArray.size_push] at *
    omega
  change StringPool.lookup (pool.bytes out) i = .ok name
  apply read_window _ _ _ clean enough
  calc
    _ = word.extract 0 (0+word.size) := by
      apply (ByteArray.extract_eq_extract_iff_getElem (as := pool.bytes out) (bs := word)
        (i := i) (j := 0) (len := word.size) enough (by omega)).mpr
      intro k hk
      have actual : out.data[pool.pos+i+k]? = some word[k] := same.2.1 _ (address k hk)
      obtain ⟨h,eq⟩ := getElem?_eq_some_iff.mp actual
      have hi : i+k < (pool.bytes out).size := by omega
      apply (ByteArray.getElem_extract (b := out) (start := pool.pos) (stop := pool.stop) (i := i+k) hi).trans
      simpa only [ByteArray.getElem_eq_getElem_data,Nat.zero_add,Nat.add_assoc] using eq
    _ = word := by simp

/-- Membership of one original terminated write suffices for success and readback
in the actual fixed-position constructor. Other writes may overlap it. -/
theorem derive_reads (src old fresh path name : ByteArray) (writes : List (Nat × ByteArray)) (pool : Area) (i : Nat)
    (member : (pool.pos+i,name.push 0) ∈ writes) (room : i+(name.push 0).size ≤ pool.len) (clean : 0 ∉ name.data) :
    let cells := writes.flatMap fun (start,bs) => bs.data.toList.mapIdx fun k b => (start+k,b)
    requirements src old fresh path = .ok cells → Compatible src cells →
      ∃ out, derive src old fresh path = .ok out ∧ StringPool.lookup (pool.bytes out) i = .ok name := by
  intro cells accepted fits
  exact ⟨_,derive_of_original accepted fits,lookup_install src name cells pool i fits room clean
    (fun _ h => List.mem_flatMap_of_mem member h)⟩
end FixedSpelling
