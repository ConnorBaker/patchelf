import Editor.Interpreter
open Editor
namespace WindowFile

structure Reads where
  len : Nat
  read : Nat → Nat → ByteArray

def original (b : ByteArray) : Reads := ⟨b.size,b.extract⟩
def take (b : Reads) (lo hi : Nat) : Reads :=
  ⟨min hi b.len-lo,fun i j => b.read (lo+i) (min (lo+j) hi)⟩
def append (a b : Reads) : Reads :=
  ⟨a.len+b.len,fun i j => a.read i j ++ b.read (i-a.len) (j-a.len)⟩

theorem take_original (b : ByteArray) (i j : Nat) :
    take (original b) i j = original (b.extract i j) := by
  simp only [take,original,ByteArray.size_extract,Reads.mk.injEq,true_and]
  funext k l; exact ByteArray.extract_extract.symm

theorem append_original (a b : ByteArray) :
    append (original a) (original b) = original (a ++ b) := by
  simp only [append,original,ByteArray.size_append,Reads.mk.injEq,true_and]
  funext k l; exact ByteArray.extract_append.symm

def put (b : Reads) (w : Nat × ByteArray) := append (append (take b 0 w.1) (original w.2))
  (take b (w.1+w.2.size) b.len)

theorem put_original (b : ByteArray) (p : Nat) (raw : ByteArray) :
    put (original b) (p,raw) = original (raw.copySlice 0 b p raw.size) := by
  simp [put,take_original,append_original,ByteArray.copySlice_eq_append]
  rfl

theorem fold_original (b : ByteArray) (ws : Header.Writes) :
    ws.foldl put (original b) = original (Header.emit b ws) := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => rcases w with ⟨p,r⟩; simp [Header.emit,List.foldl_cons,put_original,ih]
open Editor.Header

private theorem grow (b raw : ByteArray) (p : Nat) :
    b.size ≤ (raw.copySlice 0 b p raw.size).size := by
  simp [ByteArray.copySlice_eq_append]; omega

private theorem hold {b raw : ByteArray} {p : Nat} {a : Area}
    (bound : a.stop ≤ b.size) (away : a.stop ≤ p ∨ p+raw.size ≤ a.pos) :
    a.bytes (raw.copySlice 0 b p raw.size) = a.bytes b := by
  rcases away with before|after
  · have pre : a.stop ≤ min p b.size := Nat.le_min.mpr ⟨before,bound⟩
    have slice (v : ByteArray) (i : Nat) : v.extract i 0 = ByteArray.empty := by simp
    simp only [Area.bytes,ByteArray.copySlice_eq_append,ByteArray.extract_append,ByteArray.extract_extract,
      Nat.zero_add,ByteArray.size_append,ByteArray.size_extract,Nat.sub_zero,
      Nat.min_eq_left before,Nat.sub_eq_zero_of_le pre,
      slice,ByteArray.append_empty]
    calc _ = b.extract a.pos a.stop ++ ByteArray.empty := by
           apply congrArg (b.extract a.pos a.stop ++ ·); apply ByteArray.extract_eq_empty_iff.mpr; omega
         _ = _ := by simp
  · have fits : p+raw.size ≤ b.size := by unfold Area.stop at bound; omega
    obtain ⟨pre,o,post,start,w,rfl,he⟩ := splitWrite b raw p fits
    rw [←he]; exact a.bytes_replace pre o raw post w.symm (.inr (by simpa only [start,w] using after))

theorem original_field {b : ByteArray} {ws : Writes} {a : Area} (bound : a.stop ≤ b.size)
    (apart : ∀ w ∈ ws, a.stop ≤ w.1 ∨ w.1+w.2.size ≤ a.pos) :
    a.bytes (emit b ws) = a.bytes b := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨p,r⟩
    exact (ih (Nat.le_trans bound (grow b r p)) (fun _ h => apart _ (.tail _ h))).trans
      (hold bound (apart _ (.head _)))
end WindowFile
