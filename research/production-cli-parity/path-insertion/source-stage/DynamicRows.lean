import SourceStage
namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion

private def key (value : Bool) : Slot := if value then .value else .tag

def rowSpan (v : View) (p : PathPlacement) (i : Nat) (value : Bool) : Span :=
  v.format.dynamic.locate (key value) (p.dynamic.pos+i*v.format.dynamic.size)

private theorem row_coords (v : View) (p : PathPlacement) (i : Nat) (value : Bool) :
    rowSpan v p i value =
      ⟨p.dynamic.pos+i*(2*v.format.word)+(if value then v.format.word else 0),v.format.word⟩ := by
  cases value <;> simp [rowSpan,key,Format.dynamic,Schema.locate,Schema.size,Nat.two_mul]

private theorem row_apart (v : View) (p : PathPlacement) (i j : Nat) (a b : Bool)
    (different : i ≠ j ∨ a ≠ b) : Apart (rowSpan v p i a) (rowSpan v p j b) := by
  rw [row_coords,row_coords]
  unfold Apart Format.word
  cases a <;> cases b <;> cases v.format.wide <;> simp_all <;> omega

private theorem row_eq (v : View) (p : PathPlacement) (i j : Nat) (a b : Bool) :
    (rowSpan v p i a).pos = (rowSpan v p j b).pos ∧ (rowSpan v p i a).len = (rowSpan v p j b).len
      ↔ i = j ∧ a = b := by
  rw [row_coords,row_coords]
  unfold Format.word
  cases a <;> cases b <;> cases v.format.wide <;> simp <;> omega

def PathPlacement.admin (p : PathPlacement) (v : View) : List Assignment := (p.assignments v).take 5

private theorem none_here (src : ByteArray) (f : Format) (xs : List Assignment) (q : Span)
    (nz : 0 < q.len) (clear : ∀ a ∈ xs, Apart a.span q) :
    readEdits src f xs q = f.read src q.pos q.len := by
  have aux (acc : Nat) : xs.foldl (fun n (a : Assignment) =>
      if a.span.pos = q.pos ∧ a.span.len = q.len then a.value else n) acc = acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons a xs ih =>
      have outside := clear a (by simp)
      have different : ¬ (a.span.pos = q.pos ∧ a.span.len = q.len) := by unfold Apart at outside; omega
      rw [List.foldl_cons,if_neg different,ih]; exact fun z h => clear z (by simp [h])
  exact aux _

private def dynEdit (v : View) (p : PathPlacement) (i : Nat) (value : Bool) (x : Nat) : Assignment :=
  ⟨v.format.dynamic, p.dynamic.pos+i*v.format.dynamic.size,key value,x⟩

private theorem dyn_compatible (v : View) (p : PathPlacement) (i j : Nat) (a b : Bool) (x : Nat) :
    compatible (dynEdit v p i a x) (rowSpan v p j b) := by
  by_cases h : i = j ∧ a = b
  · rcases h with ⟨rfl,rfl⟩; exact Or.inl rfl
  · exact Or.inr (row_apart v p i j a b (by by_cases e : i = j <;> simp_all))

private theorem row_nonempty (v : View) (p : PathPlacement) (i : Nat) (b : Bool) :
    0 < (rowSpan v p i b).len := by
  rw [row_coords]; unfold Format.word; cases v.format.wide <;> simp

theorem rows_value (v : View) (src out : ByteArray) (p : PathPlacement)
    (reads : ∀ q, (∀ a ∈ p.assignments v, compatible a q) →
      v.format.read out q.pos q.len = readEdits src v.format (p.assignments v) q)
    (i : Nat) (b : Bool) (clear : ∀ a ∈ p.admin v, Apart a.span (rowSpan v p i b)) :
    let q := rowSpan v p i b
    v.format.read out q.pos q.len =
      if p.stop = i ∧ true = b then p.oldSize else if p.stop = i ∧ false = b then p.tag else
      if p.strsz = i ∧ true = b then p.poolSize else if p.strtab = i ∧ true = b then p.addr else
      v.format.read src q.pos q.len := by
  intro q
  let e := dynEdit v p
  have schedule : p.assignments v = p.admin v ++
      [e p.strtab true p.addr,e p.strsz true p.poolSize,e p.stop false p.tag,e p.stop true p.oldSize] := rfl
  have comp : ∀ a ∈ p.assignments v, compatible a q := by
    intro a ha
    rw [schedule,List.mem_append] at ha
    rcases ha with active | xs
    · exact Or.inr (clear a active)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at xs
      rcases xs with rfl | rfl | rfl | rfl <;> apply dyn_compatible
  rw [reads q comp,schedule]
  unfold readEdits
  have clear' := none_here src v.format (p.admin v) q (row_nonempty _ _ _ _) clear
  unfold readEdits at clear'
  rw [List.foldl_append,clear']
  have idx (j : Nat) (flag : Bool) (x : Nat) :
      (e j flag x).span.pos = q.pos ∧ (e j flag x).span.len = q.len ↔ j = i ∧ flag = b :=
    row_eq v p j i flag b
  simp only [List.foldl_cons,List.foldl_nil,idx]
  rfl

private theorem scanUntil {α : Type} (n count : Nat) (room : n < count)
    (states : Nat → α) (done : α) (step : Nat → α → Except String (ForInStep α))
    (next : ∀ i < n, step i (states i) = .ok (.yield (states (i+1))))
    (last : step n (states n) = .ok (.done done)) :
    forIn [:count] (states 0) step = .ok done := by
  have scan (k i : Nat) (sum : i+k = count) (le : i ≤ n) :
      forIn (List.range' i k) (states i) step = .ok done := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [List.range'_succ,List.forIn_cons]
      by_cases stop : i = n
      · subst i; rw [last]; rfl
      · rw [next i (by omega)]
        exact ih (i+1) (by omega) (by omega)
  simpa [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using
    scan count 0 (by omega) (by omega)

private theorem decode_rows (f : Format) (bytes : ByteArray) (span : Span) (rows : Array (Nat × Nat))
    (inside : span.within bytes.size) (whole : span.len % f.dynamic.size = 0)
    (room : rows.size < span.len/f.dynamic.size)
    (active : ∀ i : Fin rows.size, rows[i].1 ≠ 0 ∧
      f.field bytes f.dynamic (span.pos+i.val*f.dynamic.size) .tag = rows[i].1 ∧
      f.field bytes f.dynamic (span.pos+i.val*f.dynamic.size) .value = rows[i].2)
    (stop : f.field bytes f.dynamic (span.pos+rows.size*f.dynamic.size) .tag = 0) :
    f.rows bytes span = .ok rows := by
  unfold Format.rows
  simp only [inside,whole,beq_self_eq_true,Bool.and_self,ite_true,pure_bind]
  let states : Nat → MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)) :=
    fun i => ⟨none,rows.extract 0 i⟩
  let done : MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)) := ⟨some rows,rows⟩
  have go (loop : Nat → _ → Except String (ForInStep _))
      (next : ∀ i < rows.size, loop i (states i) = .ok (.yield (states (i+1))))
      (last : loop rows.size (states rows.size) = .ok (.done done)) :
      forIn [:span.len/f.dynamic.size] ⟨none,#[]⟩ loop = .ok done := by
    simpa only [states,Array.extract_empty_of_stop_le_start (by omega : 0≤0)] using
      scanUntil _ _ room states done loop next last
  rw [go]
  · rfl
  · intro i hi
    obtain ⟨nz,k,x⟩ := active ⟨i,hi⟩
    simp only [states,k,x,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,if_false]
    rw [Array.extract_succ_right (by omega) hi]
    rfl
  · simp [states,done,stop]; rfl

def rawWord (v : View) (bytes : ByteArray) (p : PathPlacement) (i : Nat) (b : Bool) : Nat :=
  let q := rowSpan v p i b
  v.format.read bytes q.pos q.len

/-- Source active rows, the numeric owners of the two revised coordinates,
    room for the extra row, and separation from the five header writes. -/
structure RowSource (v : View) (src : ByteArray) (p : PathPlacement) (old : Array (Nat × Nat)) : Prop where
  stop : p.stop = old.size
  realTag : p.tag ≠ 0
  strtab : p.strtab < old.size
  strsz : p.strsz < old.size
  distinct : p.strtab ≠ p.strsz
  inside : p.dynamic.within src.size
  whole : p.dynamic.len % v.format.dynamic.size = 0
  room : old.size+1 < p.dynamic.len/v.format.dynamic.size
  active : ∀ i : Fin old.size, old[i].1 ≠ 0 ∧ rawWord v src p i false = old[i].1 ∧
    rawWord v src p i true = old[i].2 ∧ (old[i].1 = 5 ↔ p.strtab = i.val) ∧
    (old[i].1 = 10 ↔ p.strsz = i.val)
  terminator : rawWord v src p (old.size+1) false = 0
  apart : ∀ i : Fin (old.size+2), ∀ b, ∀ a ∈ p.admin v, Apart a.span (rowSpan v p i b)

def updatedRows (p : PathPlacement) (old : Array (Nat × Nat)) :=
  (old.map (movePool p.addr p.poolSize)).push (p.tag,p.oldSize)

theorem read_rows (v : View) (src out : ByteArray) (p : PathPlacement) (old : Array (Nat × Nat))
    (source : RowSource v src p old) (sameSize : out.size = src.size)
    (reads : ∀ q, (∀ a ∈ p.assignments v, compatible a q) →
      v.format.read out q.pos q.len = readEdits src v.format (p.assignments v) q) :
    v.format.rows out p.dynamic = .ok (updatedRows p old) := by
  have length : (updatedRows p old).size = old.size+1 := by simp [updatedRows]
  have getWord (i : Nat) (hi : i < old.size+2) (b : Bool) :
      rawWord v out p i b =
        if p.stop = i ∧ true = b then p.oldSize else if p.stop = i ∧ false = b then p.tag else
        if p.strsz = i ∧ true = b then p.poolSize else if p.strtab = i ∧ true = b then p.addr else
        rawWord v src p i b :=
    rows_value v src out p reads i b (source.apart ⟨i,hi⟩ b)
  apply decode_rows
  · simpa only [sameSize] using source.inside
  · exact source.whole
  · simpa only [length] using source.room
  · intro i
    by_cases previous : i.val < old.size
    · have keep : (updatedRows p old)[i] = movePool p.addr p.poolSize old[i.val] := by
        change (updatedRows p old)[i.val]'i.isLt = _
        simp [updatedRows,Array.getElem_push,previous]
      rw [keep]
      obtain ⟨nz,k,x,tab,len⟩ := source.active ⟨i.val,previous⟩
      have valid : i.val < old.size+2 := by omega
      have notStop : p.stop ≠ i.val := by have := source.stop; omega
      refine ⟨nz,?_,?_⟩
      · change rawWord v out p i.val false = old[i.val].1
        rw [getWord _ valid]
        simp [notStop,k]
      · change rawWord v out p i.val true = (movePool p.addr p.poolSize old[i.val]).2
        rw [getWord _ valid]
        simp only [movePool,notStop,false_and,if_false,and_true]
        by_cases a : old[i.val].1 = 5
        · have atTab := tab.mp a
          have notLen : p.strsz ≠ i.val := by rw [←atTab]; exact Ne.symm source.distinct
          simp [a,atTab,notLen]
        · have nt := mt tab.mpr a
          by_cases b : old[i.val].1 = 10
          · simp [b,len.mp b]
          · simp [a,b,nt,mt len.mpr b,x]
    · have atEnd : i.val = old.size := by have lim := i.isLt; omega
      have entry : (updatedRows p old)[i] = (p.tag,p.oldSize) := by
        change (updatedRows p old)[i.val]'i.isLt = _
        simp [updatedRows,Array.getElem_push,atEnd]
      rw [entry]
      refine ⟨source.realTag,?_,?_⟩
      · change rawWord v out p i.val false = _
        rw [getWord _ (by omega)]; simp [source.stop,atEnd]
      · change rawWord v out p i.val true = _
        rw [getWord _ (by omega)]; simp [source.stop,atEnd]
  · change rawWord v out p (updatedRows p old).size false = 0
    rw [length,getWord _ (by omega)]
    simp [source.stop,source.terminator]

private theorem index_stable (p : PathPlacement) (old : Array (Nat × Nat)) (tag : Nat)
    (apart : p.tag ≠ tag) (label : String) :
    uniqueIndex (updatedRows p old) (fun(k,_) => k == tag) label =
      uniqueIndex old (fun(k,_) => k == tag) label := by
  unfold uniqueIndex
  have ids : ((updatedRows p old).zipIdx.filterMap fun (r,i) => if r.1 == tag then some i else none) =
      (old.zipIdx.filterMap fun (r,i) => if r.1 == tag then some i else none) := by
    apply Array.toList_inj.mp
    simp [updatedRows,Array.toList_zipIdx,List.zipIdx_append,List.zipIdx_map,
      List.filterMap_map,Function.comp_def,movePool,apart]
  rw [ids]

theorem updated_coordinates (v : View) (src : ByteArray) (p : PathPlacement) (old : Array (Nat × Nat))
    (source : RowSource v src p old) (other : p.tag ≠ 5 ∧ p.tag ≠ 10)
    (tab : uniqueIndex old (fun(k,_) => k == 5) "runtime string-table coordinate" = .ok p.strtab)
    (size : uniqueIndex old (fun(k,_) => k == 10) "runtime string-table coordinate" = .ok p.strsz) :
    coordinate (updatedRows p old) 5 = .ok p.addr ∧ coordinate (updatedRows p old) 10 = .ok p.poolSize := by
  have get (i : Nat) (hi : i < old.size) : (updatedRows p old)[i]? = some (movePool p.addr p.poolSize old[i]) := by
    simp [updatedRows,Array.getElem?_push,hi,Nat.ne_of_lt hi]
  have tabtag := ((source.active ⟨p.strtab,source.strtab⟩).2.2.2.1).mpr rfl
  have sizetag := ((source.active ⟨p.strsz,source.strsz⟩).2.2.2.2).mpr rfl
  change (old[p.strtab]'source.strtab).fst = 5 at tabtag
  change (old[p.strsz]'source.strsz).fst = 10 at sizetag
  constructor
  · unfold coordinate
    rw [index_stable _ _ _ other.1,tab]
    simp only [bind,Except.bind,get _ source.strtab,movePool,tabtag,beq_self_eq_true,ite_true]
    rfl
  · unfold coordinate
    rw [index_stable _ _ _ other.2,size]
    simp only [bind,Except.bind,get _ source.strsz,movePool,sizetag,beq_self_eq_true,ite_true]
    rfl
