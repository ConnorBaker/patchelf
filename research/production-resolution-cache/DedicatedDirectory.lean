import Editor.Header

/-! Interpret one row-sized zero overwrite through the actual ELF directory decoder. -/

namespace DedicatedDirectory
open Editor.Header

def blank (base : Nat) : Entry := ⟨base,0,⟨0,0⟩,0,0,0,0,0⟩
def blankBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def erasedRows (base : Nat) (rs : Array Entry) :=
  rs.map fun r => if r.base = base then blank r.base else r

private theorem word_slice (f : Format) (b : ByteArray) (p n i w : Nat)
    (full : p+n ≤ b.size) (fits : i+w ≤ n) :
    f.read b (p+i) w = f.read (b.extract p (p+n)) i w := by
  have size : (b.extract p (p+n)).size = n := by simp [ByteArray.size_extract,Nat.min_eq_left full]
  have bound : p+i+w ≤ b.size := by omega
  simp only [Format.read,word,size,Nat.not_lt_of_ge fits,Nat.not_lt_of_ge bound,ite_false,
    Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply List.forIn'_congr rfl rfl
  intro j hj acc
  have inside : j < w := by simpa [Std.Legacy.Range.size] using hj
  let k := if f.big then j else w-1-j
  have small : k < w := by dsimp [k]; split <;> omega
  have a : p+i+k < b.size := by omega
  have c : i+k < (b.extract p (p+n)).size := by omega
  dsimp only
  rw [getElem!_pos b _ a,getElem!_pos (b.extract p (p+n)) _ c,ByteArray.getElem_extract]
  simp only [Nat.add_assoc]

private theorem row_slice (f : Format) (size : Nat) (pg : Bool) (base : Nat) (b : ByteArray) (p : Nat)
    (fits : p+f.stride pg ≤ b.size) :
    readEntry f size pg base b p = readEntry f size pg base (b.extract p (p+f.stride pg)) := by
  cases f with | mk wide big =>
    cases wide <;> cases pg <;>
      simp only [readEntry,entryOf,Nat.zero_add,Format.rowOffset,Format.rowAddress,Format.rowSize,
        Format.memorySize,Format.rowInfo,Format.rowAlignment,Format.width,Format.stride,Format.pick,
        Bool.false_eq_true,ite_false,ite_true] at fits ⊢ <;>
      simp (disch := decide) only [word_slice _ b p _ _ _ fits]

@[simp] private theorem zero_size (n : Nat) : (blankBytes n).size = n := by
  change (Array.replicate n (0 : UInt8)).size = n; simp

private theorem zero_word (f : Format) (n i w : Nat) (fits : i+w ≤ n) :
    f.read (blankBytes n) i w = .ok 0 := by
  simp only [Format.read,word,zero_size,Nat.not_lt_of_ge fits,ite_false,Std.Legacy.Range.forIn_eq_forIn_range']
  generalize h : List.range' 0 [:w].size = work
  have good : ∀ j ∈ work, j < w := by simp [← h,Std.Legacy.Range.size]
  clear h
  induction work with
  | nil => rfl
  | cons j js ih =>
    have jlen := good j (by simp)
    let k := if f.big then j else w-1-j
    have bound : i+k < (blankBytes n).size := by simp only [zero_size]; dsimp [k]; split <;> omega
    have cell : (blankBytes n)[i+k]! = 0 := by
      rw [getElem!_pos (blankBytes n) _ bound]
      exact Array.getElem_replicate ..
    dsimp [k] at cell
    simp only [List.forIn_cons,cell,Nat.zero_mul,UInt8.toNat_zero,Nat.zero_add,bind,pure,Except.bind,Except.pure]
    exact ih (fun a m => good a (by simp [m]))

private theorem zero_row (f : Format) (size : Nat) (pg : Bool) (base : Nat) :
    readEntry f size pg base (blankBytes (f.stride pg)) = .ok (blank base) := by
  cases f with | mk wide big =>
    cases wide <;> cases pg <;>
      simp (disch := decide) [readEntry,entryOf,blank,Format.rowOffset,Format.rowAddress,Format.rowSize,
        Format.memorySize,Format.rowInfo,Format.rowAlignment,Format.width,Format.stride,Format.pick,
        zero_word,bind,pure,Except.bind,Except.pure]

private theorem base_read {x : Entry} (h : readEntry f size pg base b i = .ok x) : x.base = base := by
  simp only [readEntry,entryOf,bind,pure,Except.bind,Except.pure] at h
  repeat' first | split at h | contradiction
  all_goals cases h; rfl

private def gather (idx : List Nat) (read : Nat → Except String Entry) (acc : Array Entry) : Except String (Array Entry) :=
  forIn idx acc fun i a => do return .yield (a.push (← read i))

private theorem gather_map (idx : List Nat) (orig after : Nat → Except String Entry) (f : Entry → Entry)
    (agree : ∀ i ∈ idx, ∀ r, orig i = .ok r → after i = .ok (f r))
    (acc : Array Entry) (seen : gather idx orig acc = .ok rs) :
    gather idx after (acc.map f) = .ok (rs.map f) := by
  induction idx generalizing acc with
  | nil => cases seen; rfl
  | cons i is ih =>
    simp only [gather,List.forIn_cons] at seen ⊢
    cases h : orig i with
    | error e => simp [h,bind,Except.bind] at seen
    | ok r =>
      have first := agree i (by simp) r h
      simp only [h,first,bind,pure,Except.bind,Except.pure] at seen ⊢
      rw [← Array.map_push]
      exact ih (fun j hj => agree j (by simp [hj])) _ seen

def amended (raw : ByteArray) (stride k : Nat) := emit raw [(k*stride,blankBytes stride)]

private theorem windows (raw : ByteArray) (n k : Nat) (fit : k*n+n ≤ raw.size) :
    let after := amended raw n k
    after.size = raw.size ∧ (Area.mk (k*n) n).bytes after = blankBytes n ∧
    ∀ i, i ≠ k → (Area.mk (i*n) n).bytes after = (Area.mk (i*n) n).bytes raw := by
  obtain ⟨pre,old,post,atRow,width,src,write⟩ := splitWrite raw (blankBytes n) (k*n) (by simpa using fit)
  change pre ++ blankBytes n ++ post = amended raw n k at write
  have eq : (blankBytes n).size = old.size := width.symm
  refine ⟨by rw [← write,← src]; simp [eq],?_,?_⟩
  · rw [← write,← atRow]
    change ((pre ++ blankBytes n) ++ post).extract pre.size (pre.size+n) = blankBytes n
    rw [ByteArray.append_assoc,show pre.size = pre.size+0 from rfl,show pre.size+0+n = pre.size+n from rfl,
      ByteArray.extract_append_size_add]
    simp [ByteArray.extract_append]
    simpa only [zero_size] using (ByteArray.extract_zero_size (b := blankBytes n))
  · intro i ne
    rw [← write,← src]
    apply Area.bytes_replace _ _ _ _ _ eq
    rcases (show i < k ∨ k < i by omega) with h|h
    · left
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      simpa [Area.stop,atRow,Nat.succ_mul] using this
    · right
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      simpa [atRow,width,Nat.succ_mul] using this

private theorem at_index (raw : ByteArray) (f : Format) (size : Nat) (pg : Bool) (t : TableSpec) (k i : Nat)
    (stride : t.stride = f.stride pg) (len : raw.size = t.stride*t.count) (ki : k < t.count) (ii : i < t.count)
    (old : readEntry f size pg (t.pos+i*t.stride) raw (i*t.stride) = .ok r) :
    readEntry f size pg (t.pos+i*t.stride) (amended raw t.stride k) (i*t.stride) =
      .ok (if r.base = t.pos+k*t.stride then blank r.base else r) := by
  have bound (j : Nat) (h : j < t.count) : j*t.stride+t.stride ≤ raw.size := by
    simpa [len,Nat.succ_mul,Nat.mul_comm t.stride] using Nat.mul_le_mul_right t.stride (Nat.succ_le_of_lt h)
  obtain ⟨sz,selected,elsewhere⟩ := windows raw t.stride k (bound k ki)
  have base := base_read old
  have read := row_slice f size pg (t.pos+i*t.stride) (amended raw t.stride k) (i*t.stride)
    (by simpa [← stride,sz] using bound i ii)
  rw [read,← stride]
  by_cases eq : i = k
  · subst i
    rw [show (amended raw t.stride k).extract (k*t.stride) (k*t.stride+t.stride) = blankBytes t.stride from selected,
      base,ite_eq_left rfl]
    simpa only [stride] using zero_row f size pg (t.pos+k*t.stride)
  · have positive : 0 < t.stride := by
      rw [stride]; cases f with | mk wide big => cases wide <;> cases pg <;> simp [Format.stride,Format.pick]
    have different : r.base ≠ t.pos+k*t.stride := by
      intro e; apply eq; exact Nat.eq_of_mul_eq_mul_right positive (Nat.add_left_cancel (base.symm.trans e))
    rw [ite_eq_right different,show (amended raw t.stride k).extract (i*t.stride) (i*t.stride+t.stride) =
      raw.extract (i*t.stride) (i*t.stride+t.stride) from elsewhere i eq]
    have same := (row_slice f size pg _ raw (i*t.stride) (by simpa [← stride] using bound i ii)).symm.trans old
    simpa only [← stride] using same

/-- The original successful row traversal fixes both the order and on-disk base of every entry. -/
theorem entries_blank (raw : ByteArray) (f : Format) (size : Nat) (pg : Bool) (t : TableSpec)
    (stride : t.stride = f.stride pg) (len : raw.size = t.stride*t.count) (ki : k < t.count)
    (old : entries f size pg t raw = .ok (area,rs)) :
    entries f size pg t (amended raw t.stride k) = .ok (area,erasedRows (t.pos+k*t.stride) rs) := by
  let work := List.range' 0 [:t.count].size
  let read := fun (b : ByteArray) i => readEntry f size pg (t.pos+i*t.stride) b (i*t.stride)
  have parse (b : ByteArray) : entries f size pg t b = (do
      let rows ← gather work (read b) #[]
      return (⟨t.pos,t.stride*t.count⟩,rows)) := by
    simp only [entries,Std.Legacy.Range.forIn_eq_forIn_range',gather,read,work]
  rw [parse] at old ⊢
  cases seen : gather work (read raw) #[] with
  | error e => simp [seen,bind,Except.bind] at old
  | ok rows =>
    simp only [seen,bind,pure,Except.bind,Except.pure,Except.ok.injEq,Prod.mk.injEq] at old
    obtain ⟨rfl,rfl⟩ := old
    let changeRow := fun (e : Entry) => if e.base = t.pos+k*t.stride then blank e.base else e
    have matched := gather_map work (read raw) (read (amended raw t.stride k)) changeRow
      (fun i hi r h => at_index raw f size pg t k i stride len ki (by simpa [work,Std.Legacy.Range.size] using hi) h)
      #[] seen
    have done : gather work (read (amended raw t.stride k)) #[] = .ok (erasedRows (t.pos+k*t.stride) rows) := by
      simpa only [Array.map_empty,erasedRows] using matched
    rw [done]; rfl

def view (size : Nat) (t : TableSpec) (raw : ByteArray) : View :=
  ⟨size,fun i j => raw.extract (i-t.pos) (j-t.pos)⟩

/-- The unchanged ELF header elects the same bounded table. Its amended bytes decode to the original
    array with exactly the selected row blanked while preserving its physical row address. -/
theorem table_blank (raw head : ByteArray) (size : Nat) (pg : Bool) (t : TableSpec)
    (spec : tableSpec head pg = .ok t) (len : raw.size = t.stride*t.count) (ki : k < t.count)
    (old : table (view size t raw) head pg = .ok (area,rs)) :
    table (view size t (amended raw t.stride k)) head pg = .ok (area,erasedRows (t.pos+k*t.stride) rs) := by
  let good := t.stride == (format head).stride pg && t.count > 0 && t.pos+t.stride*t.count ≤ size
  have parse (b : ByteArray) (width : b.size = t.stride*t.count) :
      table (view size t b) head pg = if good then entries (format head) size pg t b else .error "unsupported ELF table" := by
    have cut : b.extract (t.pos-t.pos) (t.pos+t.stride*t.count-t.pos) = b := by simp [← width]
    simp only [table,spec,view,bind,Except.bind,cut]
    change (if good then _ else _) = _
    split <;> rfl
  rw [parse _ len] at old
  have bound : k*t.stride+t.stride ≤ raw.size := by
    simpa [len,Nat.succ_mul,Nat.mul_comm t.stride] using Nat.mul_le_mul_right t.stride (Nat.succ_le_of_lt ki)
  rw [parse _ ((windows raw t.stride k bound).1.trans len)]
  split at old
  · rename_i h
    rw [ite_eq_left h]
    have stride : t.stride = (format head).stride pg := by
      simp only [good,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1
    exact entries_blank raw (format head) size pg t stride len ki old
  · contradiction

end DedicatedDirectory
