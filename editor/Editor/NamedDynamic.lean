import Editor.Section
import Editor.AreaQuery

namespace Editor.ActiveRows

/-- Read through the first terminating row. The cursor can carry a bound for
    the remaining rows; each consumer chooses which fields of a row to read. -/
def scanM [Monad m] {cursor : Nat → Type} (read : ∀ {n}, cursor (n+1) → m α)
    (next : ∀ {n}, cursor (n+1) → cursor n) (terminates : α → Bool)
    (exhausted : List α → m (List α)) : (n : Nat) → cursor n → List α → m (List α)
  | 0, _, acc => exhausted acc.reverse
  | n+1, pos, acc => do
    let row ← read pos
    let rows := row :: acc
    if terminates row then return rows.reverse
    scanM read next terminates exhausted n (next pos) rows

end Editor.ActiveRows

namespace Editor.Dynamic
open Header (Entry Format)
private abbrev E := Except String

def require (ok : Bool) (why : String) : E Unit :=
  if ok then pure () else throw why

abbrev WordRow := Nat × Nat

def Named.cellAt (f : Header.Format) (bytes : ByteArray) (i : Nat) : E WordRow := do
  let s := 2*f.width
  let cell := bytes.extract (i*s) ((i+1)*s)
  return (← f.read cell 0 f.width, ← f.read cell f.width f.width)

theorem encode_size (f : Header.Format) (x w : Nat) : (f.encode x w).size = w := by
  simp [Header.Format.encode,Header.le]; split <;> simp [ByteArray.size]

/-- Encode each tag and operand at the file's word width and byte order, then append the supplied suffix. -/
def prefixBytes (f : Header.Format) (added : List WordRow) (old : ByteArray) : ByteArray :=
  added.foldl (fun b r => b ++ f.encode r.1 f.width ++ f.encode r.2 f.width) .empty ++ old

theorem prefix_size (f : Header.Format) (xs : List WordRow) (tail : ByteArray) :
    (prefixBytes f xs tail).size = xs.length*(2*f.width)+tail.size := by
  unfold prefixBytes
  rw [ByteArray.size_append,← List.foldl_hom ByteArray.size (g₂ := fun n (_ : WordRow) => n+2*f.width)
    (by intro b ⟨tag,value⟩; simp [encode_size]; omega),List.foldl_add_const]
  simp [Nat.mul_comm]

/-- Every interval of the supplied suffix retains its bytes, including a partial last row. -/
theorem prefix_tail (f : Format) (rs : List WordRow) (tail : ByteArray) (i j : Nat) :
    (prefixBytes f rs tail).extract (rs.length*(2*f.width)+i) (rs.length*(2*f.width)+j) = tail.extract i j := by
  rw [show prefixBytes f rs tail = prefixBytes f rs .empty ++ tail by simp [prefixBytes]]
  exact ByteArray.extract_append_size_add' (by simp [prefix_size])

theorem Named.cell_left (f : Format) (a b : ByteArray) (i : Nat) (h : (i+1)*(2*f.width) ≤ a.size) :
    Named.cellAt f (a++b) i = Named.cellAt f a i := by
  simp only [Named.cellAt]
  rw [ByteArray.extract_append,Nat.sub_eq_zero_of_le h]
  have empty : b.extract (i*(2*f.width)-a.size) 0 = ByteArray.empty := ByteArray.extract_eq_empty_iff.mpr (by simp)
  rw [empty,ByteArray.append_empty]

theorem Named.cell_right (f : Format) (a b : ByteArray) (n k : Nat) (h : a.size = n*(2*f.width)) :
    Named.cellAt f (a++b) (n+k) = Named.cellAt f b k := by
  simp only [Named.cellAt]
  rw [Nat.add_assoc n k 1, Nat.add_mul, Nat.add_mul, ←h,ByteArray.extract_append_size_add]

def scanWords (f : Header.Format) (bytes : ByteArray) (count i : Nat) (acc : List WordRow)
    (requireNull : Bool := true) : E (List WordRow) :=
  ActiveRows.scanM (cursor := fun _ => Nat) (fun i => Named.cellAt f bytes i) (·+1) (·.1 == 0)
    (fun rows => if requireNull then .error "unterminated DYNAMIC" else .ok rows) count i acc

theorem scanWords_zero : scanWords f bytes 0 i acc strict =
    (if strict then .error "unterminated DYNAMIC" else .ok acc.reverse) := rfl

theorem scanWords_succ : scanWords f bytes (n+1) i acc strict = (do
    let r ← Named.cellAt f bytes i
    if r.1 == 0 then return (r::acc).reverse
    scanWords f bytes n (i+1) (r::acc) strict) := rfl

theorem scan_frame (f : Format) (a b : ByteArray) (n m i j : Nat) (acc extra got : List WordRow)
    (ok : scanWords f a n i acc = .ok got) (room : n ≤ m)
    (cells : ∀ k < n, Named.cellAt f b (j+k) = Named.cellAt f a (i+k)) :
    scanWords f b m j (acc++extra) = .ok (extra.reverse ++ got) := by
  induction n generalizing m i j acc got with
  | zero => simp [scanWords_zero] at ok
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have first := cells 0 (by omega)
    simp only [Nat.add_zero] at first
    rw [scanWords_succ,first]; rw [scanWords_succ] at ok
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

theorem scan_skip (f : Format) (b : ByteArray) (xs : List WordRow) (n i : Nat) (acc : List WordRow)
    (live : ∀ r ∈ xs, r.1 ≠ 0)
    (cells : ∀ j (hj : j < xs.length), Named.cellAt f b (i+j) = .ok xs[j]) (strict : Bool := true) :
    scanWords f b (xs.length+n) i acc strict = scanWords f b n (i+xs.length) (xs.reverse++acc) strict := by
  induction xs generalizing i acc with
  | nil => simp
  | cons r xs ih =>
    have first := cells 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at first
    rw [List.length_cons,Nat.succ_add,scanWords_succ,first]
    simp only [bind,Except.bind,beq_iff_eq, live r (by simp),ite_false]
    rw [ih (i+1) (r::acc) (fun v hv => live v (by simp [hv]))]
    · simp [Nat.add_assoc,Nat.add_comm 1]
    · intro j hj
      have h := cells (j+1) (by simpa using hj)
      simpa [Nat.add_assoc,Nat.add_comm 1] using h

theorem scan_list (f : Format) (b : ByteArray) (entries : List WordRow) (terminal : Nat)
    (n i : Nat) (acc : List WordRow) (room : entries.length < n)
    (active : ∀ r ∈ entries, r.1 ≠ 0)
    (cells : ∀ (j : Nat) (h : j < entries.length), Named.cellAt f b (i+j) = .ok entries[j])
    (stop : Named.cellAt f b (i+entries.length) = .ok (0,terminal)) :
    scanWords f b n i acc = .ok (acc.reverse ++ entries ++ [(0,terminal)]) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le room
  rw [show n = entries.length+(k+1) by omega,scan_skip _ _ _ _ _ _ active cells,scanWords_succ,stop]
  simp [bind,Except.bind,pure,Except.pure]

private theorem scan_spec {f : Header.Format} {b : ByteArray} (n i : Nat) (acc got : List WordRow)
    (ok : scanWords f b n i acc = .ok got) :
    ∃ xs term, got = acc.reverse ++ xs ++ [(0,term)] ∧ xs.length < n ∧
      (∀ r ∈ xs, r.1 ≠ 0) ∧
      ∀ j (h : j < (xs ++ [(0,term)]).length), Named.cellAt f b (i+j) = .ok (xs ++ [(0,term)])[j] := by
  induction n generalizing i acc with
  | zero => simp [scanWords_zero] at ok
  | succ n ih =>
    rw [scanWords_succ] at ok
    cases cell : Named.cellAt f b i with
    | error e => simp [cell,bind,Except.bind] at ok
    | ok row =>
      by_cases stop : row.1 = 0
      · obtain ⟨tag,term⟩ := row
        change tag = 0 at stop
        subst tag
        simp [cell,bind,Except.bind,pure,Except.pure] at ok
        refine ⟨[],term,by simpa using ok.symm,by simp,by simp,?_⟩
        intro j hj
        have : j = 0 := by simpa using hj
        subst j; simpa using cell
      · simp [cell,bind,Except.bind,stop] at ok
        obtain ⟨xs,term,eq,room,live,cells⟩ := ih (i+1) (row::acc) ok
        refine ⟨row::xs,term,by simpa [List.append_assoc] using eq,by simpa using room,?_,?_⟩
        · simpa using And.intro stop live
        · intro j hj
          cases j with
          | zero => simpa using cell
          | succ k => simpa [Nat.add_assoc,Nat.add_comm 1 k] using cells k (by simpa using hj)
/-- A successful strict read identifies the first NULL and recovers every
    original cell through it, including its otherwise uninterpreted payload. -/
theorem scanned {f : Header.Format} {b : ByteArray} {n : Nat} {got : List WordRow}
    (ok : scanWords f b n 0 [] = .ok got) :
    ∃ xs term, got = xs ++ [(0,term)] ∧ xs.length < n ∧ (∀ r ∈ xs, r.1 ≠ 0) ∧
      ∀ i (h : i < got.length), Named.cellAt f b i = .ok got[i] := by
  obtain ⟨xs,term,eq,room,live,cells⟩ := scan_spec n 0 [] got ok
  simp at eq
  subst got
  exact ⟨xs,term,rfl,room,live,by simpa using cells⟩

abbrev namedScope := Section.scope
def namedIn (scope : Section.Scope) (s : String) :=
  scope.lookup s.toUTF8 fun _ => s!"cannot find section '{s}'. The input file is most likely statically linked"

def withNamedSections (src : ByteArray) (entry str : Entry)
    (read : Entry → Entry → ByteArray → E α) : E α := do
  let dyn := entry.file
  let strings := str.file
  require (strings.stop ≤ src.size) "data offset extends past file end"
  let pool := strings.bytes src
  require (pool[pool.size-1]? == some 0) "string table is not NUL-terminated"
  let f := Header.format src
  require (dyn.stop ≤ src.size) "data offset extends past file end"
  require (dyn.pos % f.width == 0) "section content is not naturally aligned"
  read entry str pool

def withNamedInput (src : ByteArray) (noBits : Option α)
    (read : Entry → Entry → ByteArray → E α) : E α := do
  let scope ← Section.scope src none
  let entry ← namedIn scope ".dynamic"
  if entry.kind == 8 then
    if let some result := noBits then return result
  let str ← namedIn scope ".dynstr"
  withNamedSections src entry str read

def Named.neededInput (src : ByteArray) : E (Header.Format × ByteArray × ByteArray) :=
  withNamedInput src none fun dyn _ pool => pure (Header.format src,dyn.file.bytes src,pool)

abbrev queryWords (f : Header.Format) (dyn : ByteArray) :=
  scanWords f dyn (dyn.size / (2*f.width)) 0 [] false

def queryName (pool : ByteArray) (i : Nat) :=
  (StringPool.lookup pool i).mapError fun _ => "string table index out of bounds"

/-- Each NEEDED line has its own lookup. Earlier lines survive a later invalid offset. -/
def nameLines (wanted : Nat) (pool : ByteArray) (words : List WordRow) : List (E ByteArray) :=
  words.filterMap fun (tag,i) => if tag == wanted then
    some (queryName pool i) else none

abbrev neededNames := nameLines 1

def Named.lines (tag : Nat) (src : ByteArray) : E (List (E ByteArray)) := do
  let (f,dyn,pool) ← Named.neededInput src
  return nameLines tag pool (← queryWords f dyn)

abbrev Named.neededLines := Named.lines 1

/-- SONAME printing resolves every active match before electing the last. -/
def Named.soname (src : ByteArray) : E (Option ByteArray) := do
  return (← (← Named.lines 14 src).mapM id).getLast?

/-- RPATH entries elect a name until the first RUNPATH. Every NEEDED must resolve. -/
def pathRows (words : List (Nat × α)) := words.filter fun (tag,_) => tag == 1 || tag == 15 || tag == 29

def Named.electPath [Monad m] (read : α → m β) (empty : β) (words : List (Nat × α)) : m β := do
  let mut runpath := false
  let mut path := empty
  for (tag,i) in pathRows words do
    if tag == 1 then discard <| read i
    else if tag == 29 || !runpath then
      path ← read i
      runpath := tag == 29
  return path

def Named.readPath (pool : ByteArray) := Named.electPath (queryName pool) ByteArray.empty

/-- Interpret the same ordered election at the original row positions. -/
def Named.pathOccurrence (rows : List WordRow) : Option (Nat × Nat) :=
  Named.electPath (m := Id) some none (rows.zipIdx.map fun (r,i) => (r.1,(i,r.1)))

/-- A tag needs no string lookup. Elect each present directory independently. -/
def pathsAbsent (src : ByteArray) : E Bool := do
  let ((_,ps),(_,ss)) ← Header.readDirectory src
  let named ← (← Section.inSections src ss).lookup? ".dynamic".toUTF8
  let dirs := (named.toList ++ ss.toList.filter (·.kind == 6) ++ ps.toList.filter (·.kind == 2)).map (·.file)
  if dirs.isEmpty then return false
  dirs.eraseDups.allM fun a => do
    return (Named.pathOccurrence (← queryWords (Header.format src) (a.bytes src))).isNone

def Named.withPath (src : ByteArray) (use : Entry → Entry → ByteArray → E α) : E (Option α) :=
  withNamedInput src (some none) fun dyn str pool => do
    let path ← Named.readPath pool (← queryWords (Header.format src) (dyn.file.bytes src))
    return some (← use dyn str path)

def Named.path? (src : ByteArray) := Named.withPath src fun _ _ path => pure path

private def dynamicName (area : Header.Area) (i : Nat) : Acquisition.Reading Bool := do
  let wanted := "_DYNAMIC".toUTF8.push 0
  if i+wanted.size > area.len then return false
  for c in wanted.data, p in [:wanted.size] do
    if (← Acquisition.fetch ⟨area.pos+i+p,1⟩)[0]? != some c then return false
  return true

/-- A global or weak NOTYPE symbol with default or protected visibility can expose bytes. -/
def Named.visibleUntyped (f : Format) (row info : Nat) : Acquisition.Reading Bool := do
  unless info == 0x10 || info == 0x20 do return false
  return [0,3].contains ((← Acquisition.field f (row+f.pick 13 5) 1) % 4)

/-- GNU gold's local hidden symbol declares the complete stopped DYNAMIC array. -/
def Named.dynamicSymbol (f : Header.Format) (ss : Array Entry) (table root : Entry)
    (row info owner : Nat) (object : Header.Area) : Acquisition.Reading Bool := do
  unless info == 1 && object.pos == root.va && object.len == root.file.len &&
      (ss[owner]?.map (·.base)) == some root.base do return false
  unless (← Acquisition.field f (row+f.pick 13 5) 1) % 4 == 2 do return false
  let some names := ss[table.info]? | return false
  unless names.kind == 3 do return false
  dynamicName names.file (← Acquisition.field f row 4)

end Editor.Dynamic

namespace ElfTheory.FixedDebug
open Editor.Header

/-- Change the origin of an address-relative operand in its ELF word width. -/
def shift (f : Format) (mips : Bool) (δ : BitVec (8*f.width)) (r : Nat × Nat) :=
  if mips && r.1 == 0x70000035 then (r.1,(BitVec.ofNat _ r.2 + δ).toNat) else r

/-- Interpret each row at the address where its consumer reads it. -/
def meaning (f : Format) (mips : Bool) (va : Nat) (rows : List (Nat × Nat)) :=
  rows.mapIdx fun i => shift f mips (.ofNat _ (va+2*f.width*i))

end ElfTheory.FixedDebug
