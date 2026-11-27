import CarrierHeader

/-! Substitution of one independently decoded row through the ELF directory decoder. -/

namespace DedicatedDirectory
open Editor.Header

def blank (base : Nat) : Entry := ⟨base,0,⟨0,0⟩,0,0,0,0,0⟩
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

def substituted (raw : ByteArray) (stride k : Nat) (row : ByteArray) := emit raw [(k*stride,row)]

def amended (raw : ByteArray) (stride k : Nat) := substituted raw stride k (blankBytes stride)

def replacedRows (base : Nat) (newRow : Entry) (rs : Array Entry) :=
  rs.map fun r => if r.base = base then newRow else r

theorem erasedRows_eq_replacedRows (rs : Array Entry) (base : Nat) :
    erasedRows base rs = replacedRows base (blank base) rs := by
  unfold erasedRows replacedRows
  congr 1
  funext r
  by_cases h : r.base = base <;> simp [h]

theorem filter_replacedRows (rs : Array Entry) (base : Nat) (newRow : Entry) (pred : Entry → Bool)
    (newMiss : pred newRow = false) (oldMiss : ∀ r ∈ rs.toList, r.base = base → pred r = false) :
    (replacedRows base newRow rs).toList.filter pred = rs.toList.filter pred := by
  obtain ⟨xs⟩ := rs
  simp only [replacedRows,Array.toList_map] at *
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun r h => oldMiss r (by simp [h]))
    by_cases h : x.base = base
    · simp [h,newMiss,oldMiss x (by simp) h,tail]
    · cases hit : pred x <;> simp [h,hit,tail]

private theorem windows (raw row : ByteArray) (n k : Nat) (w : row.size = n) (fit : k*n+n ≤ raw.size) :
    let after := substituted raw n k row
    after.size = raw.size ∧ (Area.mk (k*n) n).bytes after = row ∧
    ∀ i, i ≠ k → (Area.mk (i*n) n).bytes after = (Area.mk (i*n) n).bytes raw := by
  obtain ⟨pre,old,post,atRow,width,src,write⟩ := splitWrite raw row (k*n) (by simpa [w] using fit)
  change pre ++ row ++ post = substituted raw n k row at write
  have eq : row.size = old.size := width.symm
  refine ⟨by rw [← write,← src]; simp [eq],?_,?_⟩
  · rw [← write,← atRow]
    change ((pre ++ row) ++ post).extract pre.size (pre.size+n) = row
    rw [ByteArray.append_assoc,show pre.size = pre.size+0 from rfl,show pre.size+0+n = pre.size+n from rfl,
      ByteArray.extract_append_size_add]
    simp [ByteArray.extract_append,w]
    simpa only [w] using (ByteArray.extract_zero_size (b := row))
  · intro i ne
    rw [← write,← src]
    apply Area.bytes_replace _ _ _ _ _ eq
    rcases (show i < k ∨ k < i by omega) with h|h
    · left
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      simpa [Area.stop,atRow,Nat.succ_mul] using this
    · right
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      simpa [atRow,width,w,Nat.succ_mul] using this

theorem substituted_size (raw row : ByteArray) (n k : Nat) (w : row.size = n) (fit : k*n+n ≤ raw.size) :
    (substituted raw n k row).size = raw.size := (windows raw row n k w fit).1

private theorem at_index (raw row : ByteArray) (f : Format) (size : Nat) (pg : Bool) (t : TableSpec) (k i : Nat)
    (stride : t.stride = f.stride pg) (len : raw.size = t.stride*t.count) (ki : k < t.count) (ii : i < t.count)
    (w : row.size = t.stride) (decoded : readEntry f size pg (t.pos+k*t.stride) row = .ok newRow)
    (old : readEntry f size pg (t.pos+i*t.stride) raw (i*t.stride) = .ok r) :
    readEntry f size pg (t.pos+i*t.stride) (substituted raw t.stride k row) (i*t.stride) =
      .ok (if r.base = t.pos+k*t.stride then newRow else r) := by
  have bound (j : Nat) (h : j < t.count) : j*t.stride+t.stride ≤ raw.size := by
    simpa [len,Nat.succ_mul,Nat.mul_comm t.stride] using Nat.mul_le_mul_right t.stride (Nat.succ_le_of_lt h)
  obtain ⟨sz,selected,elsewhere⟩ := windows raw row t.stride k w (bound k ki)
  have base := base_read old
  have read := row_slice f size pg (t.pos+i*t.stride) (substituted raw t.stride k row) (i*t.stride)
    (by simpa [← stride,sz] using bound i ii)
  rw [read,← stride]
  by_cases eq : i = k
  · subst i
    rw [show (substituted raw t.stride k row).extract (k*t.stride) (k*t.stride+t.stride) = row from selected,
      base,ite_eq_left rfl]
    exact decoded
  · have positive : 0 < t.stride := by
      rw [stride]; cases f with | mk wide big => cases wide <;> cases pg <;> simp [Format.stride,Format.pick]
    have different : r.base ≠ t.pos+k*t.stride := by
      intro e; apply eq; exact Nat.eq_of_mul_eq_mul_right positive (Nat.add_left_cancel (base.symm.trans e))
    rw [ite_eq_right different,show (substituted raw t.stride k row).extract (i*t.stride) (i*t.stride+t.stride) =
      raw.extract (i*t.stride) (i*t.stride+t.stride) from elsewhere i eq]
    have same := (row_slice f size pg _ raw (i*t.stride) (by simpa [← stride] using bound i ii)).symm.trans old
    simpa only [← stride] using same

/-- The original successful row traversal fixes both the order and on-disk base of every entry. -/
theorem entries_substitute (raw row : ByteArray) (f : Format) (size : Nat) (pg : Bool) (t : TableSpec)
    (stride : t.stride = f.stride pg) (len : raw.size = t.stride*t.count) (ki : k < t.count)
    (w : row.size = t.stride) (decoded : readEntry f size pg (t.pos+k*t.stride) row = .ok newRow)
    (old : entries f size pg t raw = .ok (area,rs)) :
    entries f size pg t (substituted raw t.stride k row) = .ok (area,replacedRows (t.pos+k*t.stride) newRow rs) := by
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
    let changeRow := fun (e : Entry) => if e.base = t.pos+k*t.stride then newRow else e
    have matched := gather_map work (read raw) (read (substituted raw t.stride k row)) changeRow
      (fun i hi r h => at_index raw row f size pg t k i stride len ki (by simpa [work,Std.Legacy.Range.size] using hi) w decoded h)
      #[] seen
    have done : gather work (read (substituted raw t.stride k row)) #[] = .ok (replacedRows (t.pos+k*t.stride) newRow rows) := by
      simpa only [Array.map_empty,replacedRows] using matched
    rw [done]; rfl

def view (size : Nat) (t : TableSpec) (raw : ByteArray) : View :=
  ⟨size,fun i j => raw.extract (i-t.pos) (j-t.pos)⟩

/-- The header elects the same directory. All other rows retain their readings and order. -/
theorem table_substitute (raw head row : ByteArray) (size : Nat) (pg : Bool) (t : TableSpec)
    (spec : tableSpec head pg = .ok t) (len : raw.size = t.stride*t.count) (ki : k < t.count)
    (w : row.size = t.stride) (decoded : readEntry (format head) size pg (t.pos+k*t.stride) row = .ok newRow)
    (old : table (view size t raw) head pg = .ok (area,rs)) :
    table (view size t (substituted raw t.stride k row)) head pg = .ok (area,replacedRows (t.pos+k*t.stride) newRow rs) := by
  have bound : k*t.stride+t.stride ≤ raw.size := by
    simpa [len,Nat.succ_mul,Nat.mul_comm t.stride] using Nat.mul_le_mul_right t.stride (Nat.succ_le_of_lt ki)
  have width := ((windows raw row t.stride k w bound).1.trans len)
  have cut (b : ByteArray) (h : b.size = t.stride*t.count) : b.extract 0 (t.stride*t.count) = b := by simp [← h]
  simp only [table,view,spec,bind,Except.bind,Nat.sub_self,Nat.add_sub_cancel_left,cut _ len,cut _ width] at old ⊢
  let good := t.stride == (format head).stride pg && t.count > 0 && t.pos+t.stride*t.count ≤ size
  change (if good then _ else _) = _ at old ⊢
  split at old
  · rename_i h
    rw [ite_eq_left h]
    have stride : t.stride = (format head).stride pg := by
      simp only [good,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1
    exact entries_substitute raw row (format head) size pg t stride len ki w decoded old
  · contradiction

theorem table_blank (raw head : ByteArray) (size : Nat) (pg : Bool) (t : TableSpec)
    (spec : tableSpec head pg = .ok t) (len : raw.size = t.stride*t.count) (ki : k < t.count)
    (old : table (view size t raw) head pg = .ok (area,rs)) :
    table (view size t (amended raw t.stride k)) head pg = .ok (area,erasedRows (t.pos+k*t.stride) rs) := by
  have stride : t.stride = (format head).stride pg := by
    by_cases h : t.stride = (format head).stride pg
    · exact h
    · simp [table,spec,h,bind,Except.bind] at old
  have dec := zero_row (format head) size pg (t.pos+k*t.stride)
  rw [← stride] at dec
  have edit := table_substitute raw head _ size pg t spec len ki (zero_size _) dec old
  rw [erasedRows_eq_replacedRows]
  exact edit

private theorem encoded_size (f : Format) (x w : Nat) : (f.encode x w).size = w := by
  simp [Format.encode,le]; split <;> simp [ByteArray.size]

private theorem encoded_word (f : Format) (x : Nat) (w : Nat) (legal : w = 4 ∨ w = 8) (bounded : x < 256^w) :
    f.read (f.encode x w) 0 w = .ok x := by
  rcases f with ⟨wide,big⟩
  cases big <;> rcases legal with rfl | rfl <;>
    simp [Format.read,word,encoded_size,Std.Legacy.Range.forIn_eq_forIn_range',
        List.range'_succ,bind,Except.bind,pure,Except.pure] at bounded ⊢
  all_goals simp only [ByteArray.getElem_eq_getElem_data]
  all_goals simp [Format.encode,le,Array.getElem_reverse,Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat'] <;> omega

private theorem read_left (f : Format) (a b : ByteArray) (i w : Nat) (fits : i+w ≤ a.size) :
    f.read (a ++ b) i w = f.read a i w := by
  have h := word_slice f (a ++ b) 0 a.size i w (by simp) fits
  simpa only [Nat.zero_add,ByteArray.extract_append_eq_left rfl] using h

private theorem read_right (f : Format) (a b : ByteArray) (i w : Nat) (fits : i+w ≤ b.size) :
    f.read (a ++ b) (a.size+i) w = f.read b i w := by
  have h := word_slice f (a ++ b) a.size b.size i w (by simp) fits
  simpa only [ByteArray.extract_append_eq_right rfl rfl] using h

private theorem read_right_at (f : Format) (a b : ByteArray) (i w : Nat)
    (lo : a.size ≤ i) (hi : i+w ≤ (a ++ b).size) :
    f.read (a ++ b) i w = f.read b (i-a.size) w := by
  have bound := hi
  simp only [ByteArray.size_append] at bound
  simpa only [Nat.add_sub_of_le lo] using read_right f a b (i-a.size) w (by omega)

private theorem wire_decodes (f : Format) (p : Entry) (pa : ByteArray)
    (phys : pa.size = f.width) (r : represents f p size) :
    (wireProgram f p pa).size = f.stride true ∧ readEntry f size true p.base (wireProgram f p pa) = .ok p := by
  obtain ⟨kind,flags,pos,addr,len,ext,align,name,room⟩ := r
  rcases f with ⟨wide,big⟩
  cases wide <;>
    simp only [Format.width,Format.pick,Format.limit,Area.stop,Bool.false_eq_true,ite_false,ite_true] at *
  all_goals constructor
  all_goals try { simp [wireProgram,Format.width,Format.pick,Format.stride,encoded_size,phys] }
  all_goals simp only [readEntry,entryOf,wireProgram,Format.width,Format.rowSize,Format.memorySize,
    Format.rowAlignment,Format.rowInfo,Format.rowAddress,Format.rowOffset,Format.pick,Bool.false_eq_true,
    ite_false,ite_true,Nat.zero_add]
  all_goals simp (disch := simp [ByteArray.size_append,encoded_size,phys]) only [read_left,read_right_at,
    ByteArray.size_append,encoded_size,phys]
  all_goals simp (disch := first | decide | assumption) [encoded_word,room,bind,Except.bind,pure,Except.pure]
  all_goals rw [← name]

theorem header_decodes {src : ByteArray} {p : Entry} {shift width : Nat} {row : ByteArray}
    (h : header? src p shift width = some row) :
    row.size = (format src).stride true ∧
      readEntry (format src) src.size true p.base row = .ok (shortened p shift width) := by
  unfold header? at h
  dsimp only at h
  split at h <;> rename_i valid
  · obtain ⟨pa,fromSource,rfl⟩ := Option.map_eq_some_iff.mp h
    apply wire_decodes _ _ _ _ valid.1
    unfold shiftedPhysical? at fromSource
    split at fromSource
    · cases fromSource; exact valid.2
    · simp [Option.bind_eq_some_iff,guard] at fromSource
      obtain ⟨_,_,_,_,rfl⟩ := fromSource
      apply encoded_size
  · contradiction

/-- A representable target, the original physical word, and its displacement suffice.
    At zero displacement the physical bytes are copied verbatim. -/
theorem header_from_source {src : ByteArray} {p : Entry} {shift width : Nat}
    (numeric : represents (format src) (shortened p shift width) src.size)
    (pa : (physicalAt src p).size = (format src).width)
    (shiftable : shift ≠ 0 → ∃ old, (format src).read (physicalAt src p) 0 (format src).width = .ok old ∧
      old+shift < (format src).limit) :
    ∃ row, header? src p shift width = some row ∧
      readEntry (format src) src.size true p.base row = .ok (shortened p shift width) := by
  have someRow : (header? src p shift width).isSome := by
    by_cases zero : shift = 0
    · subst shift; simp [header?,numeric,pa,shiftedPhysical?]
    · obtain ⟨old,read,fits⟩ := shiftable zero
      simp [header?,numeric,pa,shiftedPhysical?,zero,read,Except.toOption,fits,guard]
  obtain ⟨row,found⟩ := Option.isSome_iff_exists.mp someRow
  exact ⟨row,found,(header_decodes found).2⟩

end DedicatedDirectory
