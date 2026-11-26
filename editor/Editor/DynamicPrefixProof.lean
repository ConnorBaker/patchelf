import Editor.DynamicWire
open Editor Header
namespace Editor.Dynamic

private theorem scan_frame (f : Format) (a b : ByteArray) (n m i j : Nat) (acc extra got : List WordRow)
    (ok : scanWords f a n i acc = .ok got) (room : n ≤ m)
    (cells : ∀ k < n, cellAt f b (j+k) = cellAt f a (i+k)) :
    scanWords f b m j (acc++extra) = .ok (extra.reverse ++ got) := by
  induction n generalizing m i j acc got with
  | zero => simp [scanWords] at ok
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have first := cells 0 (by omega)
    simp only [cellAt,Nat.add_zero] at first
    rw [scanWords,first]; rw [scanWords] at ok
    cases c : Named.cellAt f a i with
    | error e => simp [c,bind,Except.bind] at ok
    | ok r =>
      simp only [c,bind,Except.bind] at ok ⊢
      split at ok
      · rename_i h
        simp only [h,↓reduceIte,pure,Except.pure,Except.ok.injEq] at ok ⊢
        subst got; simp
      · rename_i h
        simp only [h]
        apply ih _ _ _ (r::acc) _ ok (by omega)
        intro k hk; simpa [Nat.add_assoc,Nat.add_comm 1 k] using cells (k+1) (by omega)

private theorem cell_left (f : Format) (a b : ByteArray) (i : Nat) (h : (i+1)*(2*f.width) ≤ a.size) :
    cellAt f (a++b) i = cellAt f a i := by
  simp only [cellAt, Named.cellAt]
  rw [ByteArray.extract_append,Nat.sub_eq_zero_of_le h]
  have empty : b.extract (i*(2*f.width)-a.size) 0 = ByteArray.empty := ByteArray.extract_eq_empty_iff.mpr (by simp)
  rw [empty,ByteArray.append_empty]

private theorem cell_right (f : Format) (a b : ByteArray) (n k : Nat) (h : a.size = n*(2*f.width)) :
    cellAt f (a++b) (n+k) = cellAt f b k := by
  simp only [cellAt, Named.cellAt]
  rw [Nat.add_assoc n k 1, Nat.add_mul, Nat.add_mul, ←h,ByteArray.extract_append_size_add]

theorem word_bound (f : Format) : 2^32 ≤ 256^f.width := by
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;> decide

theorem wireFits (f : Format) (a b : Nat) (tag : a < 2^32) (value : b < 256^f.width) :
    cellAt f (f.encode a f.width ++ f.encode b f.width) 0 = .ok (a,b) := by
  simp [wire_pair,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le tag (word_bound f)),Nat.mod_eq_of_lt value]

private theorem width_pos (f : Format) : 0 < 2*f.width := by
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;> decide

theorem words_of_scan (f : Format) (b : ByteArray) (n : Nat) (size : b.size = n*(2*f.width)) :
    wordsIn f b = scanWords f b n 0 [] := by
  unfold wordsIn
  dsimp only
  rw [size,Nat.mul_mod_left,Nat.mul_div_left n (width_pos f)]
  rfl

private theorem scan_skip (f : Format) (b : ByteArray) (xs : List WordRow) (n i : Nat) (acc : List WordRow)
    (live : ∀ r ∈ xs, r.1 ≠ 0)
    (cells : ∀ j (hj : j < xs.length), cellAt f b (i+j) = .ok xs[j]) (strict : Bool := true) :
    scanWords f b (xs.length+n) i acc strict = scanWords f b n (i+xs.length) (xs.reverse++acc) strict := by
  induction xs generalizing i acc with
  | nil => simp
  | cons r xs ih =>
    have first := cells 0 (by simp)
    simp only [cellAt,Nat.add_zero,List.getElem_cons_zero] at first
    rw [List.length_cons,Nat.succ_add,scanWords,first]
    simp only [bind,Except.bind,beq_iff_eq, live r (by simp),ite_false]
    rw [ih (i+1) (r::acc) (fun v hv => live v (by simp [hv]))]
    · simp [Nat.add_assoc,Nat.add_comm 1]
    · intro j hj
      have h := cells (j+1) (by simpa using hj)
      simpa [Nat.add_assoc,Nat.add_comm 1] using h

/-- The original named rows determine the ordered line results up to the first NULL or
the last complete row, even if the section ends in a partial row. -/
theorem neededLines_source (src dyn pool : ByteArray) (f : Format) (xs : List WordRow) (n : Nat)
    (input : neededInput src = .ok (f,dyn,pool)) (extent : dyn.size / (2*f.width) = xs.length+n)
    (live : ∀ r ∈ xs, r.1 ≠ 0) (cells : ∀ j (h : j < xs.length), cellAt f dyn j = .ok xs[j])
    (stop : n = 0 ∨ ∃ value, cellAt f dyn xs.length = .ok (0,value)) :
    neededLines src = .ok (neededNames pool xs) := by
  simp only [neededLines, Named.neededLines,queryWords,input,bind,Except.bind,extent]
  rw [scan_skip _ _ _ _ 0 [] live (by simpa using cells) false]
  simp only [Nat.zero_add,List.append_nil]
  cases n with
  | zero => simp [scanWords,pure,Except.pure]
  | succ n =>
    obtain ⟨v,h⟩ := stop.resolve_left (by omega)
    simp only [cellAt] at h
    rw [scanWords,h]
    simp [bind,Except.bind,pure,Except.pure,neededNames,nameLines]

private theorem scan_list (f : Format) (b : ByteArray) (entries : List WordRow) (terminal : Nat)
    (n i : Nat) (acc : List WordRow) (room : entries.length < n)
    (active : ∀ r ∈ entries, r.1 ≠ 0)
    (cells : ∀ (j : Nat) (h : j < entries.length), cellAt f b (i+j) = .ok entries[j])
    (stop : cellAt f b (i+entries.length) = .ok (0,terminal)) :
    scanWords f b n i acc = .ok (acc.reverse ++ entries ++ [(0,terminal)]) := by
  simp only [cellAt] at stop
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le room
  rw [show n = entries.length+(k+1) by omega,scan_skip _ _ _ _ _ _ active cells,scanWords,stop]
  simp [bind,Except.bind,pure,Except.pure]

/-- A nonzero prefix may be followed by any successfully stopped byte sequence. -/
private theorem join_read (f : Format) (left suffix tail : ByteArray) (xs ys : List WordRow) (n : Nat)
    (start : left.size = xs.length*(2*f.width)) (span : suffix.size = ys.length*(2*f.width))
    (whole : (left++suffix++tail).size = n*(2*f.width)) (room : xs.length+ys.length ≤ n)
    (live : ∀ r ∈ xs, r.1 ≠ 0) (cells : ∀ j (hj : j < xs.length), cellAt f left j = .ok xs[j])
    (stopped : wordsIn f suffix = .ok ys) : wordsIn f (left++suffix++tail) = .ok (xs++ys) := by
  rw [words_of_scan _ _ _ whole,show n = xs.length+(n-xs.length) by omega,scan_skip f _ xs _ _ _ live]
  · rw [words_of_scan _ _ _ span] at stopped
    simp only [Nat.zero_add,List.append_nil]
    apply (by simpa using scan_frame f suffix (left++suffix++tail) ys.length (n-xs.length) 0 xs.length [] xs.reverse ys stopped (by omega) : _)
    intro k hk
    rw [ByteArray.append_assoc,cell_right _ _ _ _ _ start,cell_left _ _ _ _ (span ▸ Nat.mul_le_mul_right _ hk)]
  · intro j hj; rw [Nat.zero_add,ByteArray.append_assoc,cell_left _ _ _ _ (start ▸ Nat.mul_le_mul_right _ hj),cells]

private theorem middle (pre a end_ : ByteArray) :
    (pre++a++end_).extract pre.size (pre.size+a.size) = a := by
  rw [←ByteArray.size_append,ByteArray.extract_append_size_left,ByteArray.extract_append_eq_right rfl (by simp)]

private theorem prefix_frame (pre was now post : ByteArray) (s : Section.Site) (t : Section.Table)
    (width : now.size = was.size) (free : directoryFree (pre++was++post) pre.size was.size)
    (named : Section.site (pre++was++post) ".dynamic".toUTF8 = .ok s)
    (site : prefixSite (pre++was++post) = .ok (s,t))
    (apart : s.names.stop ≤ pre.size ∨ pre.size+was.size ≤ s.names.pos) :
    prefixSite (pre++now++post) = .ok (s,t) ∧ format (pre++now++post) = format (pre++was++post) := by
  have ns := Section.site_frame _ _ _ _ _ s width free named apart
  have table := Section.rows_frame _ _ _ _ width free true
  constructor
  · simpa only [prefixSite,named,ns,table] using site
  · have lower : 64 ≤ pre.size := of_decide_eq_true (Bool.and_eq_true_iff.mp free).1
    have byte (w i) (lo : i < pre.size) : ((pre++w++post).data)[i]? = pre.data[i]? := by
      simp [ByteArray.data_append,Array.getElem?_append_left,lo]
    have arr (b : ByteArray) (i : Nat) : b[i]? = b.data[i]? := by
      by_cases h : i < b.size
      · rw [getElem?_pos b i h,getElem?_pos b.data _ h]; rfl
      · rw [getElem?_neg b i h,getElem?_neg b.data _ h]
    simp only [format,arr,byte now 4 (by omega),byte was 4 (by omega),byte now 5 (by omega),byte was 5 (by omega)]

private theorem write_middle (pre old raw post : ByteArray) (h : raw.size=old.size) :
    raw.copySlice 0 (pre++old++post) pre.size raw.size = pre++raw++post := by
  rw [ByteArray.copySlice_eq_append]
  have hp : (pre++old++post).extract 0 pre.size = pre := by
    rw [ByteArray.append_assoc,ByteArray.extract_append_eq_left rfl]
  have hs : (pre++old++post).extract (pre.size+old.size) (pre++old++post).size = post := by
    rw [←ByteArray.size_append,ByteArray.extract_append_eq_right rfl (by simp)]
  change (pre++old++post).extract 0 pre.size ++ raw.extract 0 (0+raw.size) ++
    (pre++old++post).extract (pre.size + min raw.size (raw.size-0)) (pre++old++post).size = _
  rw [hp,Nat.zero_add,Nat.sub_zero,Nat.min_self,ByteArray.extract_zero_size,h,hs]

/-- A cut in the original named, mapped DYNAMIC table. The live left prefix
    is followed by a stopped suffix and one available row. -/
structure SourceCut (src : ByteArray) where
  (pre left suffix spare tail post : ByteArray)
  site : Section.Site
  table : Section.Table
  (xs ys : List WordRow)
  slots : Nat
  file : src = (pre++left)++(suffix++spare)++(tail++post)
  start : left.size = xs.length*(2*(format src).width)
  span : suffix.size = ys.length*(2*(format src).width)
  vacancy : spare.size = 2*(format src).width
  whole : (left++suffix++spare++tail).size = slots*(2*(format src).width)
  room : xs.length+ys.length+1 ≤ slots
  area : site.entry.file = ⟨pre.size,(left++suffix++spare++tail).size⟩
  named : Section.site src ".dynamic".toUTF8 = .ok site
  mapped : prefixSite src = .ok (site,table)
  apart : site.names.stop ≤ (pre++left).size ∨ (pre++left).size+(suffix++spare).size ≤ site.names.pos
  free : directoryFree src (pre++left).size (suffix++spare).size
  live : ∀ r ∈ xs, r.1 ≠ 0
  cells : ∀ j (h : j < xs.length), cellAt (format src) left j = .ok xs[j]
  stopped : wordsIn (format src) suffix = .ok ys

def SourceCut.output (q : SourceCut src) (row : WordRow) :=
  (q.pre++q.left) ++ prefixBytes (format src) [row] q.suffix ++ (q.tail++q.post)

def SourceCut.permits (q : SourceCut src) (row : WordRow) (worlds : Option (List Nat) := none) :=
  prefixPermission src q.table.2 q.site.table.2 q.site.entry (q.xs++q.ys) [row]
    (prefixPayload src q.site.entry (q.xs++q.ys) [row] q.xs.length) worlds q.xs.length = .ok ()

/-- A single insertion law for every elected cut, including head and terminal. -/
theorem SourceCut.insert (q : SourceCut src) (item : WordRow) (active : item.1 ≠ 0)
    (tagFits : item.1 < 256^(format src).width) (valueFits : item.2 < 256^(format src).width) :
    prefixWords src = .ok (q.xs++q.ys) ∧ prefixWords (q.output item) = .ok (q.xs++item::q.ys) ∧
    ∀ worlds, q.permits item worlds → insertPrefix src q.table.2 q.site.table.2 q.site.entry
      (q.xs++q.ys) [item] worlds q.xs.length = .ok (q.output item) := by
  rcases q with ⟨pre,left,suffix,spare,tail,post,s,t,xs,ys,n,file,start,span,vacancy,whole,room,area,named,site,apart,free,live,cells,stopped⟩
  let f := format src
  let row := f.encode item.1 f.width ++ f.encode item.2 f.width
  have width : row.size = 2*f.width := by simp [row,encode_size,Nat.two_mul]
  have wire : cellAt f row 0 = .ok item := by simp [row,wire_pair,Nat.mod_eq_of_lt tagFits,Nat.mod_eq_of_lt valueFits,f]
  have eqn : (row++suffix).size = (suffix++spare).size := by simp [width,vacancy,Nat.add_comm,f]
  have frame := prefix_frame (pre++left) (suffix++spare) (row++suffix) (tail++post) s t eqn
    (file ▸ free) (file ▸ named) (file ▸ site) apart
  have slice (v w : ByteArray) (vw : (v++w).size = (suffix++spare).size) :
      s.entry.file.bytes ((pre++left)++(v++w)++(tail++post)) = left++v++w++tail := by
    have total : (left++suffix++spare++tail).size = (left++v++w++tail).size := by
      simp only [ByteArray.size_append] at vw ⊢; omega
    rw [area,total]
    simpa only [Area.bytes,Area.stop,ByteArray.append_assoc] using middle pre (left++v++w++tail) post
  have single : wordsIn f (row++suffix) = .ok (item::ys) := by
    simpa using join_read f row suffix .empty [item] ys (1+ys.length) (by simpa using width) span
      (by simp [width,span,Nat.add_mul,f]) (by simp) (by simpa using active)
      (by intro j hj; have : j=0 := by simpa using hj
          subst j; exact wire) stopped
  have old : wordsIn f (left++suffix++spare++tail) = .ok (xs++ys) := by
    simpa only [ByteArray.append_assoc] using join_read f left suffix (spare++tail) xs ys n start span
      (by simpa only [ByteArray.append_assoc] using whole) (by omega) live cells stopped
  have new : wordsIn f (left++row++suffix++tail) = .ok (xs++item::ys) := by
    simpa only [ByteArray.append_assoc] using join_read f left (row++suffix) tail xs (item::ys) n start
      (by simp [width,span,Nat.succ_mul,f]; omega)
      (by simp only [ByteArray.size_append,width,vacancy,f] at whole ⊢; omega)
      (by simp; omega) live cells single
  change prefixWords src = _ ∧ prefixWords ((pre++left)++(row++suffix)++(tail++post)) = _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp only [prefixWords,site,bind,Except.bind]; rw [file,slice _ _ rfl,←file]; exact old
  · simp only [prefixWords,frame.1,bind,Except.bind,frame.2,←file,slice _ _ eqn]; exact new
  · intro worlds permitted
    rw [insertPrefix,permitted]
    have pos : s.entry.file.pos+xs.length*(2*f.width) = (pre++left).size := by simp [area,start,f]
    have endPos : s.entry.file.pos+(xs++ys).length*(2*f.width) = (pre++left).size+suffix.size := by
      simp [area,start,span,List.length_append,Nat.add_mul,f]; omega
    have original : src.extract (pre++left).size ((pre++left).size+suffix.size) = suffix := by
      rw [file]; simpa only [ByteArray.append_assoc] using middle (pre++left) suffix (spare++(tail++post))
    have payload : prefixPayload src s.entry (xs++ys) [item] xs.length = row++suffix := by
      simp only [prefixPayload,show format src = f from rfl,pos,endPos,original]; rfl
    simp only [bind,Except.bind,pure,Except.pure,payload,show format src = f from rfl,pos,SourceCut.output]
    simpa only [prefixBytes,List.foldl_cons,List.foldl_nil,ByteArray.empty_append,row,←file] using
      congrArg (Except.ok (ε := String)) (write_middle (pre++left) (suffix++spare) (row++suffix) (tail++post) eqn)

theorem SourceCut.debug (q : SourceCut src) (head : q.xs = []) (absent : (q.xs++q.ys).any (·.1 == 21) = false)
    (permitted : q.permits (21,0)) :
    addDebug src = .ok (q.output (21,0)) ∧ prefixWords (q.output (21,0)) = .ok ((21,0)::q.ys) := by
  have bound := word_bound (format src)
  obtain ⟨original,changed,put⟩ := q.insert (21,0) (by decide) (by omega) (by omega)
  have read : wordsIn (format src) (q.site.entry.file.bytes src) = .ok (q.xs++q.ys) := by
    simpa [prefixWords,q.mapped,bind,Except.bind] using original
  have write := put none permitted
  simp only [head,List.length_nil,List.nil_append] at write
  rw [head,List.nil_append] at original changed absent read
  have room : (q.ys.length+1)*(2*(format src).width) ≤ q.site.entry.file.len := by
    rw [q.area,q.whole]; exact Nat.mul_le_mul_right _ (by simpa [head] using q.room)
  refine ⟨?_,changed⟩
  simp only [addDebug,checkedDebug,checkedWords,witness_ok q.mapped,bind,Except.bind,witness_ok read,
    Bool.false_eq_true,↓reduceDIte,firstNumeric,Bool.false_or,decide_eq_false (Nat.not_lt_of_ge room),write,witness_ok changed,debugWords,absent,↓reduceIte,pure,Except.pure]
  rfl

/-- Read a table made from a before of whole cells, one selected cell, and a suffix. -/
private theorem selected_cell (f : Format) (left slot tail : ByteArray) (n j : Nat)
    (before : left.size = n*(2*f.width)) (size : slot.size = 2*f.width) :
    cellAt f (left++slot++tail) j = if j < n then cellAt f left j
      else if j = n then cellAt f slot 0 else cellAt f tail (j-(n+1)) := by
  by_cases lt : j < n
  · rw [ite_eq_left lt,ByteArray.append_assoc,cell_left _ _ _ _ (before ▸ Nat.mul_le_mul_right _ lt)]
  · rw [ite_eq_right lt]
    by_cases eq : j = n
    · subst j
      rw [ite_eq_left rfl,ByteArray.append_assoc,←Nat.add_zero n,cell_right _ _ _ _ _ before,cell_left]
      simpa only [Nat.zero_add,Nat.one_mul] using Nat.le_of_eq size.symm
    · have len : (left++slot).size = (n+1)*(2*f.width) := by simp [before,size,Nat.succ_mul]
      rw [ite_eq_right eq,show j = (n+1)+(j-(n+1)) by omega,cell_right _ _ _ _ _ len]
      congr 1; omega

/-- Change a complete live row without changing the first stop or the other rows. -/
theorem changedLiveRowTable (f : Format) (left old new tail : ByteArray) (step : WordRow → WordRow)
    (xs : List WordRow) (terminal n i : Nat) (inside : i < xs.length)
    (start : left.size = i*(2*f.width)) (oldSize : old.size = 2*f.width) (newSize : new.size = 2*f.width)
    (whole : (left++old++tail).size = n*(2*f.width)) (room : xs.length < n)
    (active : ∀ r ∈ xs, r.1 ≠ 0) (live : (step xs[i]).1 ≠ 0)
    (cells : ∀ j (hj : j < xs.length), cellAt f (left++old++tail) j = .ok xs[j])
    (stop : cellAt f (left++old++tail) xs.length = .ok (0,terminal))
    (wire : cellAt f new 0 = .ok (step xs[i])) :
    wordsIn f (left++new++tail) = .ok (xs.modify i step ++ [(0,terminal)]) := by
  have neighbors (j : Nat) (h : j ≠ i) :
      cellAt f (left++new++tail) j = cellAt f (left++old++tail) j := by
    simp only [selected_cell f left new tail i j start newSize,
      selected_cell f left old tail i j start oldSize,h,ite_false]
  have size : (left++new++tail).size = n*(2*f.width) := by simpa [ByteArray.size_append,oldSize,newSize] using whole
  rw [words_of_scan _ _ _ size]
  change scanWords _ _ _ _ [] = .ok ([] ++ xs.modify i step ++ [(0,terminal)])
  apply scan_list
  · simpa using room
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_modify]
    split
    · rename_i h; subst j; exact live
    · exact active _ (List.getElem_mem ..)
  · intro j hj
    rw [Nat.zero_add,List.getElem_modify]
    split
    · rename_i h; subst j
      simpa only [selected_cell f left new tail i i start newSize,Nat.lt_irrefl,ite_false,ite_true] using wire
    · rw [neighbors j (by omega)]
      exact cells j (by simpa using hj)
  · simp only [Nat.zero_add,List.length_modify]
    rw [neighbors _ (by omega),stop]

/-- Original row bytes suffice for the whole stopped table after replacing one numeric operand. -/
theorem changedValueTable (f : Format) (left tag was raw tail : ByteArray)
    (stepValue : Nat → Nat) (xs : List WordRow) (terminal n i : Nat) (inside : i < xs.length)
    (start : left.size = i*(2*f.width)) (tagSize : tag.size = f.width)
    (wasSize : was.size = f.width) (rawSize : raw.size = f.width)
    (whole : ((left++tag)++was++tail).size = n*(2*f.width)) (room : xs.length < n)
    (active : ∀ r ∈ xs, r.1 ≠ 0)
    (cells : ∀ (j : Nat) (hj : j < xs.length), cellAt f ((left++tag)++was++tail) j = .ok xs[j])
    (stop : cellAt f ((left++tag)++was++tail) xs.length = .ok (0,terminal))
    (wire : cellAt f (tag++raw) 0 = .ok (xs[i].1, stepValue xs[i].2)) :
    wordsIn f ((left++tag)++raw++tail) =
      .ok ((xs.modify i (fun r => (r.1,stepValue r.2))) ++ [(0,terminal)]) := by
  simp only [@ByteArray.append_assoc left tag] at whole cells stop ⊢
  exact changedLiveRowTable f left (tag++was) (tag++raw) tail (fun r => (r.1,stepValue r.2)) xs terminal n i inside start
    (by simp [tagSize,wasSize]; omega) (by simp [tagSize,rawSize]; omega) whole room active
    (active xs[i] (List.getElem_mem ..)) cells stop wire

private theorem modify_prefix (xs ys : List WordRow) (i : Nat) (h : i < xs.length)
    (g : WordRow → WordRow) : (xs++ys).modify i g = xs.modify i g ++ ys := by
  simp only [List.modify_eq_set,List.getElem?_append_left h,List.set_append_left _ _ h]

/-- A fixed-width FLAGS_1 update succeeds on this original stopped table. The checked
    scalar cell is local to the request; the original directory and object permissions
    are independent of reading the proposed file. -/
structure ExistingFlag (src : ByteArray) where
    (head left tag was tail post : ByteArray) (s : Section.Site)
    (t : Section.Table) (xs : List WordRow) (terminal n i : Nat) (inside : i < xs.length)
    (f : Format) (fmt : format src = f)
    (file : src = head++((left++tag)++was++tail)++post)
    (start : left.size = i*(2*f.width)) (tagSize : tag.size = f.width) (wasSize : was.size = f.width)
    (whole : ((left++tag)++was++tail).size = n*(2*f.width)) (room : xs.length < n)
    (area : s.entry.file = ⟨head.size,((left++tag)++was++tail).size⟩)
    (named : Section.site src ".dynamic".toUTF8 = .ok s) (site : prefixSite src = .ok (s,t))
    (apart : s.names.stop ≤ head.size ∨ head.size+((left++tag)++was++tail).size ≤ s.names.pos)
    (free : directoryFree src head.size ((left++tag)++was++tail).size)
    (active : ∀ r ∈ xs, r.1 ≠ 0)
    (cells : ∀ (j : Nat) (hj : j < xs.length), cellAt f ((left++tag)++was++tail) j = .ok xs[j])
    (stop : cellAt f ((left++tag)++was++tail) xs.length = .ok (0,terminal))
    (index : (xs++[(0,terminal)]).findIdx? (fun (r : WordRow) => r.1 == flags1) = some i)
    (effective : ((flagWords (xs++[(0,terminal)])).findRev? (·.1 == flags1)).any
      (fun r => r.2 &&& nodeflib != 0) = true)
    (changed : xs[i].2 ||| nodeflib ≠ xs[i].2)
    (permission : flagPermission src t.2 s.table.2 s.entry (xs++[(0,terminal)]) i (xs[i].2 ||| nodeflib) = .ok ())
    (wire : cellAt f (tag++f.encode (xs[i].2 ||| nodeflib) f.width) 0 = .ok (xs[i].1,xs[i].2 ||| nodeflib))

def ExistingFlag.output (q : ExistingFlag src) := emit src [flagWrite q.f q.s.entry q.i
  ((q.xs[q.i]'q.inside).2 ||| nodeflib)]

theorem noDefaultLib_existing (q : ExistingFlag src) (existing := false) (page : Option Nat := none) :
    noDefaultLib src existing page = .ok q.output ∧ q.output ≠ src ∧
    prefixWords q.output = .ok (flagWords (q.xs++[(0,q.terminal)])) := by
  rcases q with ⟨head,left,tag,was,tail,post,s,t,xs,terminal,n,i,inside,f,fmt,file,start,
    tagSize,wasSize,whole,room,area,named,site,apart,free,active,cells,stop,index,effective,changed,permission,wire⟩
  simp only [ExistingFlag.output]
  let raw := f.encode (xs[i].2 ||| nodeflib) f.width
  let old := (left++tag)++was++tail
  let fresh := (left++tag)++raw++tail
  let out := head++fresh++post
  have rawSize : raw.size = f.width := by
    simp [raw,encode_size]
  have width : fresh.size = old.size := by simp [fresh,old,rawSize,wasSize]
  have frame := prefix_frame head old fresh post s t width (file ▸ free) (file ▸ named) (file ▸ site) apart
  rw [←file] at frame
  have body : s.entry.file.bytes src = old := by rw [area,file]; exact middle _ _ _
  have afterBody : s.entry.file.bytes out = fresh := by
    change s.entry.file.bytes (head++fresh++post) = fresh
    rw [area]; change (head++fresh++post).extract _ (head.size+old.size) = _
    rw [←width]; exact middle _ _ _
  have source : wordsIn (format src) (s.entry.file.bytes src) = .ok (xs++[(0,terminal)]) := by
    rw [fmt,body,words_of_scan f old n whole]
    simpa using scan_list f old xs terminal n 0 [] room active
      (by intro j hj; simpa using cells j hj) (by simpa using stop)
  have parsed : prefixWords out = .ok (flagWords (xs++[(0,terminal)])) := by
    simp only [prefixWords,show prefixSite out = _ from frame.1,bind,Except.bind,afterBody,
      show format out = _ from frame.2,fmt,flagWords,index,modify_prefix xs _ i inside]
    exact changedValueTable f left tag was raw tail (· ||| nodeflib) xs terminal n i inside start tagSize wasSize rawSize whole room active cells stop wire
  have pos : s.entry.file.pos + (2*i+1)*f.width = (head++(left++tag)).size := by
    simp [area,start,tagSize,Nat.add_mul,Nat.mul_comm,Nat.mul_assoc,Nat.add_assoc]
  have wrote : emit src [flagWrite f s.entry i (xs[i].2 ||| nodeflib)] = out := by
    change raw.copySlice 0 src _ raw.size = out
    rw [pos,file]; simpa only [old,fresh,out,ByteArray.append_assoc] using
      write_middle (head++(left++tag)) was raw (tail++post) (rawSize.trans wasSize.symm)
  have ix : (xs++[(0,terminal)])[i]! = xs[i] := by
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left inside]
  have update : updateFlags existing page src t.2 s.table.2 s.entry (xs++[(0,terminal)]) = .ok out := by
    simp only [updateFlags,index,effective,ix,beq_iff_eq,changed,ite_false,permission,fmt,wrote]
    rfl
  rw [wrote]
  refine ⟨?_, ?_,parsed⟩
  rotate_left
  · intro eq
    rw [eq] at parsed
    have input : prefixWords src = .ok (xs++[(0,terminal)]) := by
      simp only [prefixWords,site,bind,Except.bind,source]
    have rows := Except.ok.inj (input.symm.trans parsed)
    have item := congrArg (fun (rs : List WordRow) => rs[i]!) rows
    rw [ix,flagWords,index,getElem!_pos _ _ (by simp; omega),List.getElem_modify] at item
    exact changed (by simpa [List.getElem_append_left inside] using (congrArg Prod.snd item).symm)
  simp only [noDefaultLib,checkedWords,witness_ok site,bind,Except.bind,witness_ok source,update,
    witness_ok parsed,↓reduceDIte,pure,Except.pure]
  rfl

/-- The GNU provider and cross-format fixture values discharge the local scalar condition
    by computation in all four ELF formats. -/
theorem flags1_cell (f : Format) (v : Nat) (h : v = 1 ∨ v = 0x21) :
    cellAt f (f.encode flags1 f.width ++ f.encode (v ||| nodeflib) f.width) 0 =
      .ok (flags1,v ||| nodeflib) := by
  apply wireFits _ _ _ (by decide)
  rcases h with rfl|rfl <;> exact Nat.lt_of_lt_of_le (by decide) (word_bound f)
end Editor.Dynamic
