import Init.Data.Range.Lemmas
import Patchelf.Elf.MappedVersym
namespace SourceRole
open Patchelf.Elf Patchelf.Elf.ClassView

private theorem appends (xs : List Nat) (read : Nat → Except String (Option Nat))
    (bs acc out : ByteArray)
    (h : forIn xs acc (fun i a => do
      let origin ← read i
      pure (ForInStep.yield (a.push ((origin.bind (bs[·]?)).getD 0)))) = .ok out) :
    out.size = acc.size + xs.length := by
  induction xs generalizing acc with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases hr : read x with
    | error => simp [hr, bind, Except.bind] at h
    | ok o =>
      simp only [hr] at h
      have hh := ih _ h
      simp at hh ⊢
      omega

theorem read_width (v : View) (bs : ByteArray) (ls : List LoadPages) (addr size : Nat)
    (raw : ByteArray) (h : v.runtimeBytes (some ls) bs addr size = .ok raw) : raw.size = size := by
  unfold View.runtimeBytes at h
  cases ho : v.runtimeOrigin (some ls) bs addr size with
  | ok s =>
    simp only [ho] at h
    cases h
    unfold View.runtimeOrigin at ho
    cases hx : pageOrigin ls ⟨addr,size⟩ with
    | none => simp [hx,bind,Except.bind] at ho
    | some off =>
      by_cases hfit : off+size ≤ bs.size
      · simp only [hx, need, hfit, decide_true, if_true, pure_bind] at ho
        cases ho
        simp [Span.bytes, Nat.min_eq_left hfit]
      · simp [hx, need, hfit, bind, Except.bind, throw] at ho
  | error msg =>
    simp only [ho] at h
    unfold need at h
    split at h
    next =>
      simp only [pure_bind, bind_pure, Std.Legacy.Range.forIn_eq_forIn_range'] at h
      have hh := appends _ _ bs ByteArray.empty raw h
      simpa [Std.Legacy.Range.size] using hh
    next => contradiction

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.MappedVersym

abbrev Rows := Array (Nat × Nat)
abbrev present (rows : Rows) (k : Nat) := rows.any (·.1 == k)
def select (rows : Rows) (k : Nat) : Except String Nat := do
  let j ← uniqueIndex rows (·.1 == k) "versioned symbol table coordinate"
  let some (_,address) := rows[j]? | throw "missing versioned symbol coordinate"
  return address

abbrev associated (v : View) (addr : Nat) :=
  v.sections.zipIdx.filter fun (s,_) => s.kind == 11 && s.addr == addr
abbrev valid (v : View) (bs : ByteArray) (stride : Nat) (e : Section × Nat) :=
  e.1.file.within bs.size && e.1.file.len%stride == 0 &&
    v.format.field bs v.format.sectionTable (v.shBase e.2) .entrySize == stride
abbrev extent (stride : Nat) (e : Section × Nat) := e.1.file.len / stride
abbrev countFrom (es : List (Section × Nat)) (stride base : Nat) :=
  es.foldl (fun n e => max n (extent stride e)) base

theorem sectionCount (v : View) (bs : ByteArray) (stride : Nat) (es : Array (Section × Nat))
    (h : ∀ e ∈ es, valid v bs stride e = true) (base : Nat) :
    forIn es base (fun (s,i) n => do
      need (valid v bs stride (s,i)) "invalid declared symbol extent"
      pure PUnit.unit
      pure (.yield (max n (s.file.len/stride)))) =
    Except.ok (countFrom es.toList stride base) := by
  rcases es with ⟨xs⟩
  simp only [List.forIn_toArray, List.mem_toArray] at *
  induction xs generalizing base with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨s,i⟩
    simp only [List.forIn_cons, h _ (List.mem_cons_self ..), need, ↓reduceIte, pure_bind,
      List.foldl_cons, countFrom]
    exact ih _ (fun e he => h e (List.mem_cons_of_mem _ he))

theorem base_le (es : List (Section × Nat)) (stride base : Nat) :
    base ≤ countFrom es stride base := by
  induction es generalizing base with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _)

def nameAt (f : Format) (data poolBytes : ByteArray) (stride i : Nat) :
    Except String (Option ByteArray) := do
  let off := f.field data f.symbol (i*stride) .name
  if off == 0 then return none
  let some name := (StringTable.mk poolBytes).lookup off | throw "invalid versioned dynamic symbol name"
  return some name

theorem mapReads (xs : Array Nat) (read : Nat → Except String α) (values : Nat → α)
    (h : ∀ i ∈ xs, read i = .ok (values i)) :
    xs.mapM read = .ok (xs.map values) := by
  rcases xs with ⟨xs⟩
  suffices xs.mapM read = .ok (xs.map values) by simp [this] <;> rfl
  simp only [List.mem_toArray] at h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, h _ (List.mem_cons_self ..), ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),
      Except.bind, bind] <;> rfl

inductive HashBound (rows : Rows) (f : Format) (read : Nat → Nat → Except String ByteArray)
    (limit base : Nat) : Nat → Nat → Prop where
  | both {addr header g bound} (s : present rows 4 = true) (p : present rows 0x6ffffef5 = true)
      (a : select rows 4 = .ok addr) (h : read addr 8 = .ok header)
      (ga : select rows 0x6ffffef5 = .ok g) (ge : gnuExportCount f read g limit = .ok bound) :
      HashBound rows f read limit base bound (max (max base (f.read header 4 4)) bound)
  | gnu {g bound} (s : present rows 4 = false) (p : present rows 0x6ffffef5 = true)
      (ga : select rows 0x6ffffef5 = .ok g) (ge : gnuExportCount f read g limit = .ok bound) :
      HashBound rows f read limit base bound (max base bound)
  | sysv {addr header bound} (s : present rows 4 = true) (p : present rows 0x6ffffef5 = false)
      (a : select rows 4 = .ok addr) (h : read addr 8 = .ok header)
      (se : sysvExportCount f read addr (f.read header 0 4) limit = .ok bound) :
      HashBound rows f read limit base bound (max (max base (f.read header 4 4)) bound)

private theorem ok_bind (x : α) (k : α → Except String β) :
    Except.ok x >>= k = k x := rfl

private theorem selected {rows : Rows} {k addr : Nat} (h : select rows k = .ok addr) :
    ∃ j tag, uniqueIndex rows (·.1 == k) "versioned symbol table coordinate" = .ok j ∧
      rows[j]? = some (tag, addr) := by
  unfold select at h
  cases h1 : uniqueIndex rows (·.1 == k) "versioned symbol table coordinate" with
  | error => simp [h1, bind, Except.bind] at h
  | ok j =>
    cases h2 : rows[j]? with
    | none => simp [h1,h2,bind,Except.bind,throw] at h
    | some pair =>
      rcases pair with ⟨tag,a⟩
      simp only [h1,ok_bind,h2] at h
      change Except.ok a = Except.ok addr at h
      cases Except.ok.inj h
      exact ⟨j,tag,rfl,h2⟩

theorem atRole_observes (v : View) (bs : ByteArray) (ls : List LoadPages) (origin dyn : Nat)
    (rows : Rows) (ix syms stride bound base addr poolAddr : Nat) (demands : Array Nat)
    (data pool raw : ByteArray) (word : Span) (value : Nat → Option ByteArray)
    (hd : v.mappedDynamic bs ls origin = .ok (dyn,rows))
    (hp : present rows 0x6ffffff0 = true)
    (hi : uniqueIndex rows (·.1 == 0x6ffffff0) "DT_VERSYM" = .ok ix)
    (hs : select rows 6 = .ok syms) (hz : select rows 11 = .ok stride)
    (hf : stride = v.format.symbol.size)
    (hr : v.observeRelocationRows bs (some ls) rows (fun fmt _ t _ => demandedCount fmt t) = .ok demands)
    (hb : HashBound rows v.format (v.runtimeBytes (some ls) bs) (bs.size/stride)
      (demands.foldl max 0) bound base)
    (hv : ∀ e ∈ associated v syms, valid v bs stride e = true)
    (n : Nat) (hn : n = countFrom (associated v syms).toList stride base)
    (hfit : n*stride ≤ bs.size)
    (hdata : v.runtimeBytes (some ls) bs syms (n*stride) = .ok data)
    (hpool : v.mappedPool bs ls rows = .ok (poolAddr,pool))
    (hnames : ∀ i ∈ Array.range n, nameAt v.format data pool stride i = .ok (value i))
    (hword : let ptr := v.format.dynamic.locate .value (dyn+ix*v.format.dynamic.size)
             v.runtimeOrigin (some ls) bs ptr.pos ptr.len = .ok word)
    (ha : select rows 0x6ffffff0 = .ok addr) (halign : addr % 2 = 0)
    (hraw : v.runtimeBytes (some ls) bs addr (n*2) = .ok raw) :
    ∃ t, atRole v bs ls origin = .ok (some t) ∧
      t.pointer = word ∧ t.symbols = data ∧ t.names = (Array.range n).map value ∧
      t.names.size = n ∧ bound ≤ t.names.size ∧ t.indices = raw ∧
      t.indices.size = n*2 ∧ t.symbols.size = n*stride ∧
      (∀ i < bound, 2*i+1 < t.indices.size ∧ i < t.names.size) := by
  refine ⟨⟨word,data,(Array.range n).map value,raw⟩, ?_,rfl,rfl,rfl,by simp,?_,rfl,read_width _ _ _ _ _ _ hraw,read_width _ _ _ _ _ _ hdata,?_⟩
  · have hc := sectionCount v bs stride (associated v syms) hv base
    rw [← hn] at hc
    have hm := mapReads (Array.range n) _ value hnames
    have st : (stride == v.format.symbol.size) = true := beq_iff_eq.mpr hf
    clear hn hf hv hnames
    obtain ⟨_,_,_,_⟩ := selected hs
    obtain ⟨_,_,_,_⟩ := selected hz
    obtain ⟨_,_,_,_⟩ := selected ha
    cases hb
    case' both s p a h ga ge =>
      obtain ⟨_,_,_,_⟩ := selected a
      obtain ⟨_,_,_,_⟩ := selected ga
    case' sysv s p a h se => obtain ⟨_,_,_,_⟩ := selected a
    case' gnu s p ga ge => obtain ⟨_,_,_,_⟩ := selected ga
    all_goals
      simp only [atRole, ok_bind, *, if_true, pure_bind, Bool.true_or, Bool.false_eq_true,
        if_false, need, beq_self_eq_true]
      simp only [associated, valid, need, pure_bind] at hc
      rw [hc]
      simp only [ok_bind, hfit, decide_true, if_true, pure_bind, hdata, hraw]
      change (Array.mapM (nameAt v.format data pool stride) (Array.range n) >>= _) = _
      rw [hm]
      rfl
  · simp only [Array.size_map, Array.size_range]
    rw [hn]
    apply Nat.le_trans _ (base_le ..)
    cases hb <;> exact Nat.le_max_right ..
  · intro i hi
    have hle : bound ≤ base := by cases hb <;> exact Nat.le_max_right ..
    have hcn := base_le (associated v syms).toList stride base
    rw [← hn] at hcn
    change 2*i+1 < raw.size ∧ i < ((Array.range n).map value).size
    simp only [Array.size_map, Array.size_range]
    rw [read_width _ _ _ _ _ _ hraw]
    omega

#print axioms atRole_observes
end SourceRole
