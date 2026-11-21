module
public import Patchelf.Elf.ClassPlacement
public import Std.Data.ByteSlice
import all Std.Data.ByteSlice

@[expose] public section
namespace Patchelf.Elf.ClassView
/-- File pieces borrow an immutable input, and zero pieces only retain their length. -/
inductive ObjectPiece where
  | zero (n : Nat)
  | file (s : ByteSlice)

namespace ObjectPiece
def size : ObjectPiece → Nat | .zero n => n | .file s => s.size
def drop (p : ObjectPiece) (n : Nat) : ObjectPiece :=
  match p with | .zero k => .zero (k-n) | .file s => .file (s.slice n)

def samePrefix (n : Nat) : ObjectPiece → ObjectPiece → Bool
  | .zero _, .zero _ => true
  | .file x, .file y => x.slice 0 n == y.slice 0 n
  | .zero _, .file s | .file s, .zero _ => n.all fun i _ => s.getD i 0 == 0

def equal : List ObjectPiece → List ObjectPiece → Bool
  | [], ys => ys.all (·.size == 0)
  | xs, [] => xs.all (·.size == 0)
  | x::xs, y::ys =>
    if x.size = y.size then samePrefix x.size x y && equal xs ys
    else if x.size < y.size then samePrefix x.size x y && equal xs (y.drop x.size::ys)
    else samePrefix y.size x y && equal (x.drop y.size::xs) ys
termination_by xs ys => xs.length+ys.length

end ObjectPiece

namespace PieceLaw
def raw (s : ByteSlice) := s.toByteArray.data.toList
def value : ObjectPiece → List UInt8 | .zero n => List.replicate n 0 | .file s => raw s

private theorem raw_form (s : ByteSlice) : raw s = (s.byteArray.data.toList.drop s.start).take s.size := by
  simp [raw,ByteSlice.toByteArray,ByteArray.data_extract,Array.toList_extract]

private theorem raw_len (s : ByteSlice) : (raw s).length = s.size := by
  have hs := s.stop_le_size_byteArray
  rw [raw_form]
  rw [List.length_take,List.length_drop,Array.length_toList]
  change min s.size (s.byteArray.size-s.start) = s.size
  unfold ByteSlice.size; omega

private theorem slice_form (s : ByteSlice) (a b : Nat) (ab : a ≤ b) (hi : b ≤ s.size) :
    raw (s.slice a b) = ((raw s).drop a).take (b-a) := by
  have hs := s.stop_le_size_byteArray
  have h₀ := s.start_le_stop
  have hb : s.start+b ≤ s.byteArray.size := by unfold ByteSlice.size at hi; omega
  have ha : a ≤ s.size := by omega
  rw [raw_form,raw_form]
  simp only [ByteSlice.slice,Nat.min_eq_left ha,Nat.min_eq_left hi,dif_pos hb,dif_pos (show s.start+a≤s.start+b by omega)]
  change (s.byteArray.data.toList.drop (s.start+a)).take ((s.start+b)-(s.start+a)) = _
  rw [List.drop_take,List.take_take,List.drop_drop,Nat.min_eq_left (by omega)]
  congr 1 <;> omega
private theorem value_len : ∀ p : ObjectPiece, (value p).length = p.size
  | .zero _ => by simp [value,ObjectPiece.size]
  | .file s => raw_len s

private theorem value_drop (p : ObjectPiece) (n : Nat) (h : n ≤ p.size) :
    value (p.drop n) = (value p).drop n := by
  cases p with
  | zero k => simp [ObjectPiece.drop,value]
  | file s => exact (slice_form s n s.size h (Nat.le_refl _)).trans (by apply List.take_of_length_le; simp [raw_len])

private theorem getD_raw (s : ByteSlice) (i : Nat) (h : i < s.size) :
    s.getD i 0 = (raw s)[i]'(by simpa [raw_len] using h) := by
  simp only [raw_form, List.getElem_take, List.getElem_drop]
  simp only [ByteSlice.getD,dif_pos h]; rfl

private theorem zero_iff (s : ByteSlice) (n : Nat) (h : n ≤ s.size) :
    (∀ i : Fin n, s.getD i 0 = 0) ↔ (raw s).take n = List.replicate n 0 := by
  have len : ((raw s).take n).length = n := by simp [raw_len,Nat.min_eq_left h]
  constructor
  · intro f
    apply List.ext_getElem (by simp [len])
    intro i hi _
    rw [len] at hi
    simpa [getD_raw s i (by omega)] using f ⟨i,hi⟩
  · intro eq i
    have := congrArg (fun xs : List UInt8 => xs[i.val]?) eq
    have hi : i.val < (raw s).length := by rw [raw_len]; omega
    simpa [getD_raw s i (by omega),List.getElem?_eq_getElem hi] using this

private theorem all_zero (s : ByteSlice) (n : Nat) :
    (n.all fun i _ => s.getD i 0 == 0) = true ↔ ∀ i : Fin n, s.getD i 0 = 0 := by
  simp [Nat.all_eq_finRange_all]

private theorem prefix_eq (x y : ObjectPiece) (n : Nat) (hx : n ≤ x.size) (hy : n ≤ y.size) :
    ObjectPiece.samePrefix n x y = true ↔ (value x).take n = (value y).take n := by
  cases x <;> cases y
  case zero.zero => simp_all [ObjectPiece.samePrefix,ObjectPiece.size,value]
  case zero.file a s =>
    change n ≤ a at hx
    simp only [ObjectPiece.samePrefix,all_zero,zero_iff s n hy,value,List.take_replicate,Nat.min_eq_left hx]
    exact eq_comm
  case file.zero s a =>
    change n ≤ a at hy
    simp only [ObjectPiece.samePrefix,all_zero,zero_iff s n hx,value,List.take_replicate,Nat.min_eq_left hy]
  case file.file a b =>
    change ((a.slice 0 n).toByteArray == (b.slice 0 n).toByteArray) = true ↔ _
    have eq (x y : ByteArray) : (x == y) = true ↔ x.data.toList=y.data.toList := by
      letI := byteArrayLawfulBEq
      simp [ByteArray.ext_iff]
    rw [eq]
    change raw _ = raw _ ↔ _
    rw [slice_form a 0 n (by omega) hx,slice_form b 0 n (by omega) hy]
    simp [value]
private theorem empty_iff (xs : List ObjectPiece) :
    xs.all (·.size == 0) = true ↔ xs.flatMap value = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,←value_len x]

private theorem consume {a b c d : List UInt8} (h : a.length=b.length) :
    a=b ∧ c=d ↔ a++c=b++d :=
  ⟨fun ⟨e,f⟩ => e ▸ f ▸ rfl,fun e => List.append_inj e h⟩

private theorem shorter (a b c d : List UInt8) (h : a.length≤b.length) :
    a=b.take a.length ∧ c=b.drop a.length ++ d ↔ a++c=b++d := by
  rw [consume (by simp [Nat.min_eq_left h]),←List.append_assoc,List.take_append_drop]

theorem equal_values : ∀ xs ys : List ObjectPiece,
    ObjectPiece.equal xs ys = true ↔ xs.flatMap value = ys.flatMap value
  | [],ys => by rw [ObjectPiece.equal,empty_iff]; exact eq_comm
  | x::xs,[] => by simp only [ObjectPiece.equal, empty_iff, List.flatMap_nil]
  | x::xs,y::ys => by
    rw [ObjectPiece.equal]
    split <;> rename_i h
    · rw [Bool.and_eq_true,prefix_eq x y _ (by omega) (by omega),equal_values xs ys]
      simp only [List.flatMap_cons,List.take_of_length_le (by rw [value_len]; omega : (value x).length≤x.size),
        List.take_of_length_le (by rw [value_len]; omega : (value y).length≤x.size)]
      exact consume (by simpa [value_len] using h)
    · split <;> rename_i lt
      · rw [Bool.and_eq_true,prefix_eq x y _ (by omega) (by omega),equal_values xs (y.drop x.size::ys)]
        simp only [List.flatMap_cons,value_drop y x.size (by omega),
          List.take_of_length_le (by simp only [value_len, Nat.le_refl] : (value x).length≤x.size)]
        simpa [value_len] using shorter (value x) (value y) (xs.flatMap value) (ys.flatMap value) (by simp [value_len]; omega)
      · rw [Bool.and_eq_true,prefix_eq x y _ (by omega) (by omega),equal_values (x.drop y.size::xs) ys]
        simp only [List.flatMap_cons,value_drop x y.size (by omega),
          List.take_of_length_le (by simp only [value_len, Nat.le_refl] : (value y).length≤y.size)]
        simpa only [value_len, eq_comm (a:=value y), eq_comm (a:=ys.flatMap value), eq_comm (a:=value y ++ ys.flatMap value)] using shorter (value y) (value x) (ys.flatMap value) (xs.flatMap value) (by simp [value_len]; omega)
termination_by xs ys => xs.length+ys.length
def streamRelation : Setoid (List ObjectPiece) :=
  ⟨fun xs ys => xs.flatMap value = ys.flatMap value, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

abbrev Semantic := Quotient streamRelation
def meaning : Semantic → List UInt8 := Quotient.lift (List.flatMap value) fun _ _ h => h
instance : BEq Semantic where
  beq := Quotient.lift₂ ObjectPiece.equal fun a b c d h k => by
    apply Bool.eq_iff_iff.mpr
    rw [equal_values,equal_values,show a.flatMap value=c.flatMap value from h,show b.flatMap value=d.flatMap value from k]

instance : LawfulBEq Semantic where
  rfl {x} := Quotient.inductionOn x fun a => (equal_values a a).mpr rfl
  eq_of_beq {x y} := Quotient.inductionOn₂ x y fun a b h => Quotient.sound ((equal_values a b).mp h)

def byteAt (s : Semantic) (i : Fin (meaning s).length) : UInt8 := (meaning s)[i]
end PieceLaw
end Patchelf.Elf.ClassView
