import Patchelf.Elf.ClassPlacement
namespace Patchelf.Research.ClassWrites
open Elf ClassView

deriving instance DecidableEq, ReflBEq, LawfulBEq for Slot

/-- The old table/segment loops and ordered group propagate identical errors
    and intermediate buffers, including on duplicate and overlapping assignments. -/
theorem putFields_loop (f : Format) (b : ByteArray) (s : Schema) (base : Nat)
    (xs : List (Slot × Nat)) : f.putFields b s base xs =
    (do let mut buf := b
        for (slot,value) in xs do buf ← f.put buf s base slot value
        return buf) := by
  induction xs generalizing b with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨slot,value⟩
    simp only [Format.putFields,List.foldlM_cons,List.forIn_cons]
    cases hw : f.put b s base slot value with
    | error e => rfl
    | ok out => exact ih out

private abbrev digitByte (value i : Nat) := (value >>> (8*i)).toUInt8
private def paint (f : Format) (src : ByteArray) (pos width value n : Nat) :=
  (List.range n).foldl (fun b i => b.set! (pos + f.digit width i) (digitByte value i)) src

private theorem paint_zero : paint f b p w x 0 = b := rfl
private theorem paint_succ : paint f b p w x (n+1) =
    (paint f b p w x n).set! (p+f.digit w n) (digitByte x n) := by
  simp [paint,List.range_succ]

private theorem set_size (b : ByteArray) (i : Nat) (x : UInt8) :
    (b.set! i x).size = b.size := by
  cases b; simp [ByteArray.set!,ByteArray.size]

private theorem put_digit (f : Format) (b : ByteArray) (s : Schema) (base : Nat)
    (slot : Slot) (x : Nat) :
    let row := s.locate slot base
    (0 < row.len ∧ row.pos+row.len ≤ b.size ∧ x < 256^row.len) →
    f.put b s base slot x = .ok (paint f b row.pos row.len x row.len) := by
  intro row ⟨nz,bound,fit⟩
  have within : row.within b.size = true := by simpa [Span.within] using bound
  unfold Format.put
  simp only [← show row = s.locate slot base from rfl,decide_eq_true nz,within,decide_eq_true fit,
    Bool.and_self,ite_true,pure_bind,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  simp [paint,digitByte,Std.Legacy.Range.size,List.range_eq_range']
  rfl

private theorem paint_size : (paint f b p w x n).size = b.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paint_succ,set_size,ih]

private theorem set_read (b : ByteArray) (i j : Nat) (x : UInt8) (bound : i < b.size) :
    (b.set! i x)[j]? = if i = j then some x else b[j]? := by
  cases b with
  | mk data =>
    change (data.set! i x)[j]? = if i = j then some x else data[j]?
    simp [Array.getElem?_setIfInBounds,show i < data.size from bound]

private theorem digit_lt (f : Format) (h : k < w) : f.digit w k < w := by
  unfold Format.digit; split <;> omega

private theorem digit_inj (f : Format) (hi : i < w) (hj : j < w) :
    f.digit w i = f.digit w j ↔ i = j := by
  unfold Format.digit; split <;> omega

private theorem paint_read (f : Format) (b : ByteArray) (p w x k n : Nat)
    (bound : p+w ≤ b.size) (hk : k < w) (hn : n ≤ w) :
    (paint f b p w x n)[p+f.digit w k]? =
        if k < n then some (digitByte x k) else b[p+f.digit w k]? := by
  induction n with
  | zero => simp [paint_zero]
  | succ n ih =>
    have nlt : n < w := by omega
    have fit : p+f.digit w n < (paint f b p w x n).size := by
      rw [paint_size]; have := digit_lt f nlt; omega
    rw [paint_succ,set_read _ _ _ _ fit,ih (by omega)]
    simp only [Nat.add_right_inj,digit_inj f nlt hk]
    split <;> rename_i eq
    · subst n; simp
    · split <;> split <;> first | rfl | omega

private theorem paint_outside (f : Format) (b : ByteArray) (p w x n j : Nat)
    (bound : p+w ≤ b.size) (hn : n ≤ w) (outside : j < p ∨ p+w ≤ j) :
    (paint f b p w x n)[j]? = b[j]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lim := digit_lt f (show n < w by omega)
    rw [paint_succ,set_read _ _ _ _ (by rw [paint_size]; omega),if_neg (by omega),ih (by omega)]

/-- Base-256 most-significant-first accumulation is the quotient by the as-yet
    unread low-order bytes. No class width enumeration. -/
private theorem accumulated (x w n : Nat) (val : x < 256^w) (hn : n ≤ w) :
    (List.range n).foldl (fun acc i => acc*256+(digitByte x (w-1-i)).toNat) 0 = x / 256^(w-n) := by
  induction n with
  | zero => simp [Nat.div_eq_of_lt val]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]; simp only [List.foldl_cons,List.foldl_nil]
    rw [ih (by omega)]
    have j : w-n = (w-(n+1))+1 := by omega
    have k : w-1-n = w-(n+1) := by omega
    rw [j,k,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    change _ * 256 + (x >>> (8 * (w-(n+1)))) % 256 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,show (2:Nat)^8 = 256 from rfl]
    omega

private theorem fold_same (xs : List α) (init : β) {a b : β → α → β}
    (agree : ∀ i ∈ xs, ∀ acc, a acc i = b acc i) : xs.foldl a init = xs.foldl b init := by
  induction xs generalizing init with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons,agree i (by simp)]
    exact ih _ (fun j hj => agree _ (by simp [hj]))

theorem read_of_digits (f : Format) (b : ByteArray) (p w x : Nat)
    (fit : x < 256^w) (digits : ∀ i < w, b[p+f.digit w i]? = some (digitByte x i)) :
    f.read b p w = x := by
  unfold Format.read
  simp only [pure_bind,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,←List.range_eq_range']
  change (List.range w).foldl _ 0 = _
  rw [← show x / 256^(w-w) = x by simp,← accumulated x w w fit (Nat.le_refl _)]
  apply fold_same
  intro i hi acc
  have hi' := List.mem_range.mp hi
  simp only [digits _ (by omega : w-1-i < w),Option.getD_some]

/-- The old range loops and the individually sequenced dynamic pair are
    definitionally the same two assignments, even on a failed first write. -/
theorem putFields_pair (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (a c : Slot) (x y : Nat) :
    f.putFields b s base [(a,x),(c,y)] = (do
      let after ← f.put b s base a x
      f.put after s base c y) := by
  simp [Format.putFields,List.foldlM_cons]

private theorem start_le (s : Schema) (slot : Slot) (p : Nat) : p ≤ (s.locate slot p).pos := by
  induction s generalizing p with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    rcases head with ⟨label,n⟩
    by_cases hit : (label == slot) = true
    · simp [Schema.locate,hit]
    · exact Nat.le_trans (Nat.le_add_right p n) (by simpa [Schema.locate,hit] using ih (p+n))

private theorem fields_apart (s : Schema) (a b : Slot) (p : Nat) (different : a ≠ b) :
    let x := s.locate a p
    let y := s.locate b p
    x.pos+x.len ≤ y.pos ∨ y.pos+y.len ≤ x.pos := by
  induction s generalizing p with
  | nil => simp [Schema.locate]
  | cons head tail ih =>
    rcases head with ⟨k,w⟩
    by_cases ka : k = a
    · subst k
      have eq : (a == b) = false := by simpa using different
      have self : (a == a) = true := by simp
      simp only [Schema.locate,self,ite_true,eq,Bool.false_eq_true,if_false]
      exact Or.inl (start_le tail b (p+w))
    · have ne : (k == a) = false := by simpa using ka
      simp only [Schema.locate,ne,Bool.false_eq_true,if_false]
      split
      · exact Or.inr (start_le tail a (p+w))
      · exact ih (p+w)

def Fits (s : Schema) (base size : Nat) (slot : Slot) (x : Nat) : Prop :=
  let row := s.locate slot base
  0 < row.len ∧ row.pos+row.len ≤ size ∧ x < 256^row.len

/-- Success, same length, decoded update, disjoint frame and arbitrary byte
    effects of the actual class/endian scalar writer. -/
theorem scalar (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (slot : Slot) (x : Nat)
    (fit : Fits s base b.size slot x) :
    ∃ out, f.put b s base slot x = .ok out ∧ out.size = b.size ∧
    (∀ k, f.field out s base k = if k = slot then x else f.field b s base k) ∧
    (∀ i < (s.locate slot base).len,
      out[(s.locate slot base).pos+f.digit (s.locate slot base).len i]? = some (digitByte x i)) ∧
    (∀ j, j < (s.locate slot base).pos ∨ (s.locate slot base).pos+(s.locate slot base).len ≤ j →
      out[j]? = b[j]?) := by
  let w := s.locate slot base
  let out := paint f b w.pos w.len x w.len
  have write := put_digit f b s base slot x fit
  have digits (i : Nat) (hi : i < w.len) :
      out[w.pos+f.digit w.len i]? = some (digitByte x i) := by
    simpa [out,hi] using paint_read f b w.pos w.len x i w.len fit.2.1 hi (Nat.le_refl _)
  have outside := paint_outside f b w.pos w.len x w.len
  refine ⟨out,write,paint_size,?_,digits,fun j hj => outside j fit.2.1 (Nat.le_refl _) hj⟩
  intro k
  by_cases eq : k = slot
  · subst k
    rw [if_pos rfl]
    exact read_of_digits f out w.pos w.len x fit.2.2 digits
  · rw [if_neg eq]
    let q := s.locate k base
    have pieces := fields_apart s k slot base eq
    change q.pos+q.len ≤ w.pos ∨ w.pos+w.len ≤ q.pos at pieces
    unfold Format.field Format.read
    simp only [pure_bind,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
      Std.Legacy.Range.size,Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,←List.range_eq_range']
    apply congrArg Id.run
    apply congrArg pure
    apply fold_same
    intro i hi acc
    have ilt : i < q.len := List.mem_range.mp hi
    have dj := digit_lt f (show q.len-1-i < q.len by omega)
    have hj : q.pos+f.digit q.len (q.len-1-i) < w.pos ∨
        w.pos+w.len ≤ q.pos+f.digit q.len (q.len-1-i) := by omega
    change _ + (out[q.pos+f.digit q.len (q.len-1-i)]?.getD 0).toNat = _
    rw [outside _ fit.2.1 (Nat.le_refl _) hj]

/-- Each successfully fitted assignment updates the named scalar. Applying
    assignments in order gives last-writer semantics for a repeated slot. -/
theorem group (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (edits : List (Slot × Nat))
    (fit : ∀ e ∈ edits, Fits s base b.size e.1 e.2) :
    ∃ out, f.putFields b s base edits = .ok out ∧ out.size = b.size ∧
      ∀ k, f.field out s base k =
        edits.foldl (fun n e => if k = e.1 then e.2 else n) (f.field b s base k) := by
  induction edits generalizing b with
  | nil => exact ⟨b,rfl,rfl,fun _ => rfl⟩
  | cons e edits ih =>
    rcases e with ⟨slot,x⟩
    obtain ⟨mid,first,sz,read,_,_⟩ := scalar f b s base slot x (fit (slot,x) (by simp))
    obtain ⟨out,rest,last,all⟩ := ih mid (fun e he => sz ▸ fit e (by simp [he]))
    refine ⟨out,?_,last.trans sz,?_⟩
    · simpa [Format.putFields,List.foldlM_cons,first,bind,Except.bind] using rest
    · intro k
      simpa only [List.foldl_cons,read] using all k

/-- Actual moved-pool section group in insertDynamicString. The source header
    record, its current file extent and the three requested fitting values
    determine the fresh offset/address/length, retaining its name and link. -/
theorem poolHeader (f : Format) (b : ByteArray) (base off addr len : Nat)
    (fit : ∀ e ∈ [(Slot.offset,off),(.address,addr),(.fileSize,len)],
      Fits f.sectionTable base b.size e.1 e.2) :
    ∃ out, f.putFields b f.sectionTable base [(.offset,off),(.address,addr),(.fileSize,len)] = .ok out ∧
      out.size = b.size ∧
      let new := f.field out f.sectionTable base
      let old := f.field b f.sectionTable base
      new .offset = off ∧ new .address = addr ∧ new .fileSize = len ∧
      new .name = old .name ∧ new .link = old .link := by
  obtain ⟨out,w,sz,all⟩ := group f b f.sectionTable base _ fit
  exact ⟨out,w,sz,all .offset,all .address,all .fileSize,all .name,all .link⟩

/-- Actual LOAD size update. The affine mapping's original offset/address
    survive and both its file and memory coverage reach the elected new end. -/
theorem poolLoad (f : Format) (b : ByteArray) (base len : Nat)
    (fit : ∀ e ∈ [(Slot.fileSize,len),(.memorySize,len)], Fits f.program base b.size e.1 e.2) :
    ∃ out, f.putFields b f.program base [(.fileSize,len),(.memorySize,len)] = .ok out ∧
      let new := f.field out f.program base
      let old := f.field b f.program base
      new .fileSize = len ∧ new .memorySize = len ∧ new .address = old .address ∧ new .offset = old .offset := by
  obtain ⟨out,w,_,all⟩ := group f b f.program base _ fit
  exact ⟨out,w,all .fileSize,all .memorySize,all .address,all .offset⟩

/-- Raw-byte frame for a sequence. It also applies to a read from another
    schema or another base. Each byte outside all declared writes is retained. -/
theorem group_frame (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (edits : List (Slot × Nat))
    (fit : ∀ e ∈ edits, Fits s base b.size e.1 e.2)
    (done : f.putFields b s base edits = .ok out) (j : Nat)
    (apart : ∀ e ∈ edits, j < (s.locate e.1 base).pos ∨
      (s.locate e.1 base).pos+(s.locate e.1 base).len ≤ j) : out[j]? = b[j]? := by
  induction edits generalizing b with
  | nil => cases done; rfl
  | cons e edits ih =>
    rcases e with ⟨slot,x⟩
    obtain ⟨mid,first,sz,_,_,frame⟩ := scalar f b s base slot x (fit (slot,x) (by simp))
    have ok : f.putFields mid s base edits = .ok out := by
      simpa [Format.putFields,List.foldlM_cons,first,bind,Except.bind] using done
    exact (ih mid (fun e he => sz ▸ fit e (by simp [he])) ok
      (fun e he => apart e (by simp [he]))).trans (frame j (apart (slot,x) (by simp)))

theorem load_loop (f : Format) (b : ByteArray) (base n : Nat) :
    f.putFields b f.program base [(.fileSize,n),(.memorySize,n)] =
      (do let mut target := b
          for slot in [Slot.fileSize,.memorySize] do target ← f.put target f.program base slot n
          return target) := by
  rw [putFields_pair]
  simp only [List.forIn_cons,List.forIn_nil]
  cases h : f.put b f.program base .fileSize n with
  | error e => rfl
  | ok mid =>
    cases h' : f.put mid f.program base .memorySize n <;>
      simp only [bind,Except.bind,pure,Except.pure,h']
