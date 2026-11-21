import SingleSource
import ScalarWord
import ScalarOnly
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace SingleSource.PhysicalRows

private local instance : LawfulBEq Span where
  eq_of_beq := by intro a b h; cases a; cases b; simpa [BEq.beq, instBEqSpan.beq] using h
  rfl := by intro a; cases a; simp [BEq.beq, instBEqSpan.beq]

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def writable (oldTag : Nat) (key : Slot) : Bool :=
  pathTag oldTag || ((oldTag == 5 || oldTag == 10) && key == .value)

def cell (f : Format) (area : Span) (i : Nat) (key : Slot) : Span :=
  f.dynamic.locate key (area.pos+i*f.dynamic.size)

def retained (f : Format) (area : Span) (old : Array (Nat × Nat)) : List Span :=
  cell f area old.size .tag :: old.toList.zipIdx.flatMap fun (row,i) =>
    [.tag,.value].filterMap fun key =>
      if writable row.1 key then none else some (cell f area i key)

def supplies (f : Format) (src : ByteArray) (ws : Words) (area : Span) (i : Nat)
    (key : Slot) (t n : Nat) : Bool :=
  let base := area.pos+i*f.dynamic.size
  let c := cell f area i key
  let row := Span.mk base f.dynamic.size
  if pathTag t then n < 256^f.word && ws.contains (c,encode f c.len n)
  else (f.put (row.bytes src) f.dynamic 0 key n).toOption.any fun b => ws.contains (row,b)

def evidence (f : Format) (src : ByteArray) (ws : Words) (keep : List Span)
    (area : Span) (i : Nat) (k : Slot) (t n : Nat) : Bool :=
  let c := cell f area i k
  if writable t k then supplies f src ws area i k t n
  else keep.contains c && f.read src c.pos c.len == n

private theorem put_read {f : Format} (put : f.put b s p k x = .ok a) :
    f.field a s p k = x := by
  open Patchelf.Research.ClassWrites in
  by_cases fit : Fits s p b.size k x
  · obtain ⟨a',g,_,read,_,_⟩ := scalar f b s p k x fit
    rw [put] at g
    simpa [Except.ok.inj g] using read k
  · exfalso
    unfold Fits at fit
    unfold Format.put at put
    simp only [Bool.and_eq_true,decide_eq_true_eq,Span.within] at put
    split at put
    · exact fit (by grind)
    · contradiction

theorem scalar {f : Format} {area : Span} {i t n : Nat} {k : Slot}
    (kind : k = .tag ∨ k = .value) (permitted : Licensed src ws keep)
    (h : evidence f src ws keep area i k t n = true) :
    f.field (emit src ws) f.dynamic (area.pos+i*f.dynamic.size) k = n := by
  let c := cell f area i k
  let loc := area.pos+i*f.dynamic.size
  let row : Span := ⟨loc,f.dynamic.size⟩
  have width : c.len=f.word := by rcases kind with rfl|rfl <;> rfl
  by_cases edit : writable t k = true
  · have supplied : supplies f src ws area i k t n = true := by simpa [evidence,edit] using h
    by_cases path : pathTag t = true
    · have facts : n < 256^f.word ∧ (c,encode f c.len n) ∈ ws := by
        simpa [supplies,path,c] using supplied
      exact Research.ShiftedRows.emitted_word f c n width facts.1 permitted facts.2
    · have got : ((f.put (row.bytes src) f.dynamic 0 k n).toOption.any fun b => ws.contains (row,b)) = true := by
        simpa [supplies,path,loc,row] using supplied
      cases wrote : f.put (row.bytes src) f.dynamic 0 k n with
      | error e => simp [wrote,Except.toOption] at got
      | ok bytes =>
        have mem : (row,bytes) ∈ ws := by simpa [wrote,Except.toOption] using got
        have bounds : loc+f.dynamic.size ≤ (emit src ws).size := by simpa [row] using (permitted.1 (row,bytes) mem).1
        exact (f.field_bytes (emit src ws) f.dynamic loc bounds k).symm.trans (by
          rw [show row.bytes (emit src ws) = bytes from DynamicRows.written permitted mem]
          exact put_read wrote)
  · have facts : c ∈ keep ∧ f.read src c.pos c.len=n := by simpa [evidence,edit,c] using h
    exact (c.read_congr (DynamicRows.preserved permitted facts.1) (permitted.2 c facts.1).1
      (emit_size ..) f _ _ (Nat.le_refl _) (Nat.le_refl _)).trans facts.2

/-- The same conditions also give the projected field equation required by Placed.decoded. -/
theorem projected (q : Project src raw force) (area : Span) (i : Nat) (k : Slot) (t n : Nat)
    (kind : k = .tag ∨ k = .value) (permitted : Licensed src q.p.words keep)
    (h : evidence q.s.view.format src q.p.words keep area i k t n = true)
    (supported : (q.p.model src q.s.view.format).support q.s.view.format.dynamic
      (area.pos+i*q.s.view.format.dynamic.size)) :
    (q.p.model src q.s.view.format).row q.s.view.format.dynamic
      (area.pos+i*q.s.view.format.dynamic.size) k = n := by
  let m := q.p.model src q.s.view.format
  let base := area.pos+i*q.s.view.format.dynamic.size
  have field : q.s.view.format.field m.out q.s.view.format.dynamic base k =
      m.row q.s.view.format.dynamic base k := congrFun (rowAt_eq src q.p.words q.frame.install supported) k
  change m.row q.s.view.format.dynamic base k = n
  rw [←field,show m.out = emit src q.p.words from model_out]
  exact scalar kind permitted h

/-- With one old path occurrence, each result row retains its original ordinal.
    Frame the old scalar fields, then inspect only the actual assignments for editable cells. -/
def decoded (q : Project src raw force) (r : PathNameRole) (area : Span) :
    Except String (PLift (q.s.view.format.rows (image q.p src) area = .ok (rows q r))) := do
  let f := q.s.view.format
  let want := rows q r
  let keep := retained f area r.rows
  let key := fun (i : Nat) => (r.rows[i]?).elim 0 Prod.fst
  let eqn := fun i k n => evidence f src q.p.words keep area i k (key i) n
  let ⟨h⟩ ← demand ((r.rows.filter (fun v => pathTag v.1)).size = 1 ∧ r.rows.size = want.size ∧
    area.within src.size = true ∧ area.len % f.dynamic.size=0 ∧ want.size < area.len/f.dynamic.size)
    "requires a single existing path with stable row ordinals"
  let ⟨allow⟩ ← demand (Licensed src q.p.words keep) "actual writes conflict with retained source fields"
  let ⟨active⟩ ← demand (∀ i : Fin want.size, want[i].1 ≠ 0 ∧
    eqn i.val .tag want[i].1 = true ∧ eqn i.val .value want[i].2 = true) "source row or editing assignment differs"
  let ⟨endAt⟩ ← demand (evidence f src q.p.words keep area want.size .tag 0 0 = true)
    "missing retained source terminator"
  return ⟨CompactProof.decode_rows f _ area want (by simpa [image] using h.2.2.1)
    h.2.2.2.1 h.2.2.2.2 (fun i => ⟨(active i).1,scalar (Or.inl rfl) allow (active i).2.1,
      scalar (Or.inr rfl) allow (active i).2.2⟩) (scalar (Or.inl rfl) allow endAt)⟩

end SingleSource.PhysicalRows
#print axioms SingleSource.PhysicalRows.decoded
