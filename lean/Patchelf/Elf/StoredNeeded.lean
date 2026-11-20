module

public import Patchelf.Elf.ClassCacheNotes
public import Std.Data.ByteSlice
public import Std.Data.Iterators.Lemmas.Producers.Range
import all Std.Data.ByteSlice

@[expose] public section
namespace Patchelf.Elf.StringTable

private theorem scanned_end (bs : ByteArray) (lo i : Nat) (b : ByteArray) (hlo : lo ≤ i)
    (h : findNullFrom bs lo i = some b) : bs[lo+b.size]? = some 0 ∧ bs.extract lo (lo+b.size) = b := by
  rw [findNullFrom.eq_def] at h
  split at h
  · rename_i hi
    split at h
    · obtain rfl := Option.some.inj h
      rw [ByteArray.size_extract, Nat.min_eq_left (Nat.le_of_lt hi), Nat.add_sub_of_le hlo]
      simp [*]
    · exact scanned_end bs lo (i+1) b (by omega) h
  · contradiction
termination_by bs.size-i

theorem lookup_window {st : StringTable} (h : st.lookup i = some wanted) :
    st.bytes[i+wanted.size]? = some 0 ∧ st.bytes.extract i (i+wanted.size) = wanted := by
  unfold lookup at h
  split at h
  · contradiction
  · exact scanned_end _ _ _ _ (Nat.le_refl _) h
private theorem slice_eq (b : ByteArray) (i j : Nat) (h : i ≤ j) (k : j ≤ b.size) :
    (b.toByteSlice i j).toByteArray = b.extract i j := by
  simp [ByteArray.toByteSlice, h, k, ByteSlice.toByteArray, ByteSlice.size, ByteSlice.start,
    ByteSlice.stop, ByteSlice.byteArray, Nat.add_sub_of_le h]

private theorem window {st : StringTable} (h : st.lookup off = some b) :
    (st.bytes.toByteSlice off (off+b.size) == b.toByteSlice) = true := by
  obtain ⟨stop, same⟩ := lookup_window h
  obtain ⟨inRange, _⟩ := getElem?_eq_some_iff.mp stop
  change ((_ : ByteSlice).toByteArray == (_ : ByteSlice).toByteArray) = true
  rw [slice_eq _ _ _ (by omega) (by omega), slice_eq _ 0 _ (by omega) (Nat.le_refl _),
    ByteArray.extract_zero_size, same]
  cases b with | mk arr => exact beq_self_eq_true arr
end Patchelf.Elf.StringTable

namespace Patchelf.Elf.StoredNeeded
open ClassView

/-- One physical word can be interpreted in independently selected string tables. -/
structure Site where
  version : Bool
  word : Span
  runtime : StringTable
  linked : StringTable

abbrev Names := ByteArray × ByteArray

def Site.names (s : Site) (i : Nat) : Option Names := do
  return (← s.runtime.lookup i, ← s.linked.lookup i)

def Site.codes (s : Site) := List.range (min (min s.runtime.bytes.size s.linked.bytes.size) (256^s.word.len))

/-- The stored-code policy considers every suffix start in both original tables. -/
def Site.choose (s : Site) (wanted : Names) :=
  s.codes.find? (fun i => decide (s.names i = some wanted))

def Site.matchesWindows (s : Site) (i : Nat) (w : Names) : Bool :=
  let r := i+w.1.size
  let l := i+w.2.size
  s.runtime.bytes[r]? == some 0 && s.linked.bytes[l]? == some 0 &&
    s.runtime.bytes.toByteSlice i r == w.1.toByteSlice &&
    s.linked.bytes.toByteSlice i l == w.2.toByteSlice && decide (s.names i = some w)

theorem Site.matchesWindows_eq (s : Site) (i : Nat) (w : Names) :
    s.matchesWindows i w = decide (s.names i = some w) := by
  by_cases h : s.names i = some w
  · obtain ⟨x,y⟩ := w
    cases r : s.runtime.lookup i <;> cases l : s.linked.lookup i <;> simp_all [Site.names]
    simp [Site.matchesWindows, (StringTable.lookup_window r).1, (StringTable.lookup_window l).1,
      StringTable.window r, StringTable.window l, Site.names, *]
  · simp [Site.matchesWindows, h]
/-- The compiler uses the same first-code election without materializing its candidate list. -/
def Site.chooseImpl (s : Site) (w : Names) : Option Nat :=
  (0...(min (min s.runtime.bytes.size s.linked.bytes.size) (256^s.word.len))).iter.find?
    (fun i => s.matchesWindows i w)

@[csimp] theorem Site.choose_eq_chooseImpl : Site.choose = Site.chooseImpl := by
  funext s w
  simp only [Site.choose, Site.chooseImpl, Site.codes, Site.matchesWindows_eq, List.range_eq_toList_rco,
    ← Std.Rco.toList_iter, Std.Iter.find?_toList]

theorem Site.choose_sound {s : Site} {wanted : Names} {i : Nat} (h : s.choose wanted = some i) :
    s.names i = some wanted := of_decide_eq_true (List.find?_some (p := fun n => decide (s.names n = some wanted)) h)

/-- Last option wins, each name is substituted once as read from the source. -/
def rename (options : List Names) (name : ByteArray) := (options.reverse.lookup name).getD name

def action (options : List Names) (old : Bool × Names) : Bool × Names :=
  (old.1,rename options old.2.1,rename options old.2.2)

/-- A successful query reports the slices that determine its result. -/
structure Q (α : Type) where
  run : ByteArray → Except String (α × List Span)
  replay : ∀ {src dst x ss}, run src = .ok (x,ss) →
    (∀ s ∈ ss, s.bytes dst = s.bytes src) → run dst = .ok (x,ss)

def give (x : α) : Q α := ⟨fun _ => .ok (x,[]), fun eq _ => eq⟩
def fail (why : String) : Q α := ⟨fun _ => .error why, fun e => by cases e⟩

def thenQ (q : Q α) (k : α → Q β) : Q β where
  run file := do
    let (a,ss) ← q.run file
    let (b,ts) ← (k a).run file
    return (b,ss++ts)
  replay := by
    intro src dst x ss h frame
    cases hq : q.run src with
    | error e => simp [hq,Bind.bind,Except.bind] at h
    | ok a =>
      obtain ⟨a,ls⟩ := a
      cases hk : (k a).run src with
      | error e => simp [hq,hk,Bind.bind,Except.bind] at h
      | ok b =>
        obtain ⟨b,rt⟩ := b
        simp [hq,hk,Bind.bind,Except.bind,pure,Except.pure] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [q.replay hq (fun s hs => frame s (List.mem_append_left _ hs))]
        simp [Bind.bind,Except.bind,(k a).replay hk (fun s hs => frame s (List.mem_append_right _ hs)),
          pure,Except.pure]

instance : Monad Q where pure := give; bind := thenQ

def fetch (s : Span) : Q ByteArray where
  run src := .ok (s.bytes src,[s])
  replay := by
    intro src dst x ss eq fr
    cases eq
    rw [fr s (by simp)]

def liftE : Except String α → Q α | .ok a => pure a | .error e => fail e
def guardQ (b : Bool) (why : String) : Q Unit := liftE (need b why)

abbrev Words := List (Span × ByteArray)

/-- The first assignment at this byte controls it. Source licensing checks every consumer. -/
def assigned (ws : Words) (i : Nat) : Option UInt8 :=
  ws.findSome? fun (s,b) => if s.pos ≤ i then b[i-s.pos]? else none

def oneCopy (dest : ByteArray) (pos : Nat) (b : ByteArray) : ByteArray :=
  b.copySlice 0 dest pos (min b.size (dest.size-pos))

@[simp] private theorem one_size : (oneCopy dest pos b).size = dest.size := by
  simp only [oneCopy, ByteArray.copySlice_eq_append, ByteArray.size_data, Nat.zero_add,
    ByteArray.size_append, ByteArray.size_extract, Nat.sub_zero]
  omega

private theorem one_at (h : i < dest.size) :
    (oneCopy dest pos b)[i]'(by simpa using h) =
      (if pos ≤ i then b[i-pos]? else none).getD dest[i] := by
  simp only [oneCopy, ByteArray.copySlice_eq_append, ByteArray.getElem_eq_getElem_data,
    ByteArray.data_append, ByteArray.data_extract, Array.getElem_append, Array.getElem_extract,
    Array.size_append, Array.size_extract, ByteArray.size_data, Nat.zero_add, Nat.sub_zero,
    getElem?_def]
  grind

/-- Reverse-order copies implement the first assignment at each byte. -/
def emit (src : ByteArray) (ws : Words) : ByteArray :=
  ws.foldr (fun (s,b) dest => oneCopy dest s.pos b) src

@[simp] theorem emit_size : (emit src ws).size = src.size := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa only [emit,List.foldr_cons,one_size] using ih

private theorem at_emit {i : Nat} (h : i < src.size) :
    (emit src ws)[i]'(by simpa using h) = (assigned ws i).getD src[i] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨s,b⟩
    change (oneCopy (emit src ws) s.pos b)[i]'(by simpa using h) = _
    rw [one_at (by simpa using h),ih]
    simp only [assigned,List.findSome?_cons]
    cases (if s.pos ≤ i then b[i-s.pos]? else none) <;> rfl

/-- Finite source equations on the proposed code bytes and the original read footprint. -/
def Licensed (src : ByteArray) (ws : Words) (reads : List Span) : Prop :=
  (∀ w ∈ ws, w.1.pos+w.1.len ≤ src.size ∧ w.1.len = w.2.size ∧
    ∀ j : Fin w.2.size, assigned ws (w.1.pos+j) = some w.2[j.val]) ∧
  (∀ s ∈ reads, s.pos+s.len ≤ src.size ∧
    ∀ w ∈ ws, ∀ j : Fin w.2.size, s.pos ≤ w.1.pos+j → w.1.pos+j < s.pos+s.len →
      src[w.1.pos+j]? = some w.2[j.val])

instance (src : ByteArray) (ws : Words) (reads : List Span) : Decidable (Licensed src ws reads) := by
  unfold Licensed; infer_instance

theorem emit_word (h : Licensed src ws reads) (hw : (s,b) ∈ ws) : s.bytes (emit src ws) = b := by
  obtain ⟨fit,len,codes⟩ := h.1 (s,b) hw
  dsimp only at fit len codes
  unfold Span.bytes
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract,emit_size,Nat.min_eq_left fit]
    omega
  · intro i hi hb
    have valid : s.pos+i < src.size := by omega
    rw [ByteArray.getElem_extract, at_emit valid, codes ⟨i,hb⟩]
    rfl

theorem emit_read (h : Licensed src ws reads) (hs : s ∈ reads) : s.bytes (emit src ws) = s.bytes src := by
  obtain ⟨fit,bytes⟩ := h.2 s hs
  apply (ByteArray.extract_eq_extract_iff_getElem (by simpa using fit) fit).2
  intro i hi
  have inside : s.pos+i < src.size := by omega
  rw [at_emit inside]
  cases hval : assigned ws (s.pos+i) with
  | none => rfl
  | some v =>
    obtain ⟨⟨w,b⟩,hw,hb⟩ := List.exists_of_findSome?_eq_some hval
    dsimp only at hb
    split at hb
    next le =>
      obtain ⟨hj,rfl⟩ := getElem?_eq_some_iff.mp hb
      have loc : w.pos+(s.pos+i-w.pos) = s.pos+i := by omega
      have same := bytes (w,b) hw ⟨s.pos+i-w.pos,hj⟩ (by dsimp; omega) (by dsimp; omega)
      simpa only [loc, getElem?_pos src (s.pos+i) inside,Option.some.injEq] using same.symm
    next => contradiction

def scalar (f : Format) (s : Span) : Q Nat := do
  return f.read (← fetch s) 0 s.len

def dynamicRows (f : Format) (pos : Nat) : Nat → Q (List (Nat × Span))
  | 0 => fail "unterminated dynamic table"
  | fuel+1 => do
    let tag ← scalar f (f.dynamic.locate .tag pos)
    if tag == 0 then return []
    return (tag,f.dynamic.locate .value pos) :: (← dynamicRows f (pos+f.dynamic.size) fuel)

def versions (f : Format) (v : Span) (pos : Nat) : Nat → Q (List Span)
  | 0 => pure []
  | n+1 => do
    guardQ (pos+16 ≤ v.pos+v.len) "truncated version header"
    let next ← scalar f ⟨pos+12,4⟩
    guardQ (if n == 0 then next == 0 else next ≥ 16 && next%4 == 0) "version count or link differs"
    return ⟨pos+4,4⟩ :: (← versions f v (pos+next) n)

/-- Elect metadata from the same header and table interpretations as a full file view.
    The trace retains just the declared header/table slices; all locations in the view
    and all subsequent payload requests remain absolute file offsets. -/
def tables (size : Nat) : Q (View × (Nat → Slot → Nat) × (Nat → Slot → Nat)) := do
  let f ← liftE (identify (← fetch ⟨0,16⟩))
  let hdr ← fetch ⟨0,f.header.size⟩
  guardQ (hdr.size == f.header.size) "truncated ELF header"
  let h := f.field hdr f.header 0
  let table := fun (pos len : Nat) => do
    let span := Span.mk pos len
    guardQ (span.within size) "invalid header table extent"
    fetch span
  let po := h .phoff
  let so := h .shoff
  let programs ← table po (h .phnum*h .phentsize)
  let sections ← table so (h .shnum*h .shentsize)
  let program := fun (fmt : Format) base => fmt.field programs fmt.program (base-po)
  let sectionRow := fun (fmt : Format) base => fmt.field sections fmt.sectionTable (base-so)
  let v ← liftE (viewTables hdr size program sectionRow)
  return (v,fun i => program f (v.phBase i),fun i => sectionRow f (v.shBase i))

def noRuntimeCache (size : Nat) : Q Unit := do
  let (v,program,_) ← tables size
  let some strings := v.sections[v.names]? | fail "invalid section name table"
  guardQ (strings.kind == 3) "invalid section name table"
  let table : StringTable := ⟨← fetch strings.file⟩
  guardQ (!(v.sections.any fun sec => table.lookup sec.name == some ".note.nixos.ldcache".toUTF8))
    "cached foreign replacement requires cache policy"
  let areas ← liftE (runtimeNoteAreas v size program)
  for a in areas do
    let notes ← liftE (cacheNotesIn v.format a (← fetch a.area))
    guardQ notes.isEmpty "foreign dependency edit requires absence of a mapped NixOS resolution note"

def select (size : Nat) : Q ((Format × List Site) × Option Span) := do
  let (v,program,sectionRow) ← tables size
  let f := v.format
  let di ← liftE (uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC")
  let ph := program di
  let backing := fun va n => liftE (v.backingWith size program va n)
  let dyn ← backing (ph .address) (ph .fileSize)
  guardQ (dyn.pos == ph .offset && dyn.len%f.dynamic.size == 0) "invalid PT_DYNAMIC file backing"
  let rows ← dynamicRows f dyn.pos (dyn.len/f.dynamic.size)
  let active := (rows.length+1)*f.dynamic.size
  let owns := fun (s : ClassView.Section) => s.kind == 6 && s.addr == ph .address && s.file.pos == dyn.pos
  let exact := fun s => owns s && s.file.len == dyn.len
  -- Keep the former election when present; otherwise require a single matching live prefix.
  let sameExtent := v.sections.any exact
  let si ← liftE (uniqueIndex v.sections (fun s => if sameExtent then exact s else owns s && active ≤ s.file.len)
    "SHT_DYNAMIC active prefix")
  let some sh := v.sections[si]? | fail "missing selected SHT_DYNAMIC"
  guardQ (active ≤ dyn.len && active ≤ sh.file.len) "DYNAMIC active prefix exceeds declaration"
  let linked := fun (i : Nat) => do
    let some sec := v.sections[i]? | fail "missing owner"
    let some pool := v.sections[sec.link]? | fail "missing linked pool"
    guardQ (pool.kind == 3 && pool.file.within size) "invalid linked string table"
    return (⟨← fetch pool.file⟩ : StringTable)
  let ds ← linked si
  let coord : Nat → Q Nat := fun tag => do
    let [(_,s)] := rows.filter (fun r => r.1 == tag) | fail "missing or duplicate DYNAMIC coordinate"
    scalar f s
  let rt : StringTable := ⟨← fetch (← backing (← coord 5) (← coord 10))⟩
  let needed := rows.filterMap fun (t,s) => if t == 1 then some (⟨false,s,rt,ds⟩ : Site) else none
  if rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) then
    let va ← coord 0x6ffffffe
    let count ← coord 0x6fffffff
    let vi ← liftE (uniqueIndex v.sections (fun s => s.kind == 0x6ffffffe && s.addr == va) "runtime-associated VERNEED")
    let some ver := v.sections[vi]? | fail "missing version table"
    guardQ (ver.file == (← backing va ver.file.len) && count > 0 && count ≤ ver.file.len/16 &&
      count == sectionRow vi .info) "inconsistent version need extent"
    let vs ← linked vi
    let files ← versions f ver.file ver.file.pos count
    return ((f,needed ++ files.map (fun s => ⟨true,s,rt,vs⟩)),some ver.file)
  return ((f,needed),none)

abbrev Value := Bool × Names

def unword : List UInt8 → Nat
  | [] => 0
  | b::bs => b.toNat + 256*unword bs

def word : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, v => v.toUInt8 :: word n (v/256)

theorem unword_word (width v : Nat) (fits : v < 256^width) : unword (word width v) = v := by
  induction width generalizing v with
  | zero => simp [unword,word] at *; omega
  | succ width ih =>
    have fit : v/256 < 256^width := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using fits)
    change v % 256 + 256 * unword (word width (v/256)) = v
    rw [ih _ fit,Nat.mod_add_div]

def digits (f : Format) (bytes : List UInt8) := if f.msb then bytes.reverse else bytes

def encode (f : Format) (width value : Nat) : ByteArray := ⟨(digits f (word width value)).toArray⟩

def index (f : Format) (b : ByteArray) := unword (digits f b.data.toList)

theorem index_encode {f : Format} (fit : i < 256^width) : index f (encode f width i) = i := by
  cases h : f.msb <;> simp [index,encode,digits,h,unword_word _ _ fit]

def decode (f : Format) (s : Site) (word : ByteArray) : Except String Value :=
  let i := index f word
  match s.names i with
  | some names => .ok (s.version,names)
  | none => .error (if i ≥ s.runtime.bytes.size || i ≥ s.linked.bytes.size
      then "string table index out of bounds" else "string table is not NUL-terminated")

/-- Raw hash, flags, other (including the hidden bit), runtime and section-linked names. -/
abbrev Auxiliary := Nat × Nat × Nat × Names
abbrev VersionRequirements := List (Nat × List Auxiliary)

/-- Shared logical auxiliary decoder, independent of byte acquisition. -/
def auxiliaryAt (f : Format) (s : Site) (raw : ByteArray) (last : Bool) :
    Except String ((Nat × Auxiliary) × Nat) := do
  let index := f.read raw 8 4
  let some names := s.names index | throw "invalid version auxiliary string reference"
  let stride := f.read raw 12 4
  need (if last then stride == 0 else stride ≥ 16 && stride%4 == 0) "auxiliary count or link differs"
  return ((index,f.read raw 0 4,f.read raw 4 2,f.read raw 6 2,names),stride)

def auxiliary (f : Format) (s : Site) (raw : ByteArray) (last : Bool) :=
  Prod.map Prod.snd id <$> auxiliaryAt f s raw last

def descriptor (f : Format) (first : ByteArray) (off extent : Nat) : Except String (Nat × Nat) := do
  let rev := f.read first 0 2
  let count := f.read first 2 2
  need (rev == 1 && count > 0 && count ≤ extent/16 && off > 0 && off%4 == 0)
    "invalid version auxiliary descriptor"
  return (rev,count)

def chainAt (f : Format) (extent : Span) (s : Site) (pos : Nat) :
    Nat → Q (List (Nat × Auxiliary))
  | 0 => pure []
  | n+1 => do
    guardQ (extent.pos ≤ pos && pos+16 ≤ extent.pos+extent.len) "version auxiliary outside elected extent"
    let raw ← fetch ⟨pos,16⟩
    let (aux,stride) ← liftE (auxiliaryAt f s raw (n == 0))
    return aux :: (← chainAt f extent s (pos+stride) n)

def unindexed (xs : Nat × List (Nat × Auxiliary)) : Nat × List Auxiliary :=
  (xs.1,xs.2.map Prod.snd)

def requirementAt (f : Format) (extent : Span) (s : Site) : Q (Nat × List (Nat × Auxiliary)) := do
  let base := s.word.pos-4
  let first ← fetch ⟨base,4⟩
  let off ← scalar f ⟨base+8,4⟩
  let (rev,count) ← liftE (descriptor f first off extent.len)
  return (rev,← chainAt f extent s (base+off) count)

def requirement (f : Format) (extent : Span) (s : Site) :=
  unindexed <$> requirementAt f extent s

def requirements (size : Nat) : Q ((Format × List Site) × VersionRequirements) := do
  let ((f,ss),extent) ← select size
  let some body := extent | return ((f,ss),[])
  return ((f,ss),← (ss.filter (·.version)).mapM (requirement f body))

abbrev Assignment := Value × ByteArray

/-- Keep the original word when possible, otherwise elect a joint source-pool code. -/
def representation (f : Format) (s : Site) (input : ByteArray) (old wanted : Value) :=
  if old = wanted then some input else (s.choose wanted.2).map (encode f s.word.len)

def Claimed (src : ByteArray) (opts : List Names) (f : Format) (s : Site) (a : Assignment) : Prop :=
  decode f s (s.word.bytes src) = .ok a.1 ∧
  representation f s (s.word.bytes src) a.1 (action opts a.1) = some a.2

theorem claimed_target (h : Claimed src opts f s a) : decode f s a.2 = .ok (action opts a.1) := by
  obtain ⟨orig,has⟩ := h
  have role : s.version = a.1.1 := by
    unfold decode at orig
    cases q : s.names (index f (s.word.bytes src)) with
    | none => simp [q] at orig
    | some n => exact congrArg Prod.fst (show (s.version,n) = a.1 by simpa [q] using orig)
  unfold representation at has
  split at has
  next eq =>
    rw [← Option.some.inj has,← eq]
    exact orig
  next =>
    cases c : s.choose (action opts a.1).2 with
    | none => simp [c] at has
    | some i =>
      simp [c] at has
      have mem : i ∈ s.codes := List.mem_of_find?_eq_some c
      have fit : i < 256 ^ s.word.len := by
        exact Nat.lt_of_lt_of_le (List.mem_range.mp mem) (Nat.min_le_right _ _)
      rw [← has]
      simp [decode,index_encode fit,Site.choose_sound c,role,action]

def marked (r : Except String α) : Except String {a // r = .ok a} :=
  match r with | .ok a => .ok ⟨a,rfl⟩ | .error e => .error e

private theorem marked_ok (h : r = .ok x) : marked r = .ok ⟨x,h⟩ := by cases h; rfl

def stored (o : Option α) : Except String {x // o = some x} :=
  match o with | some x => .ok ⟨x,rfl⟩ | none => .error "no common stored index for runtime and section names"

private theorem stored_ok (h : o = some x) : stored o = .ok ⟨x,h⟩ := by cases h; rfl

def chooseWord (src : ByteArray) (opts : List Names) (f : Format) (s : Site) :
    Except String { a // Claimed src opts f s a } := do
  let ⟨v,h⟩ ← marked (decode f s (s.word.bytes src))
  let ⟨b,hb⟩ ← stored (representation f s (s.word.bytes src) v (action opts v))
  return ⟨(v,b),h,hb⟩

private theorem choose_claim (h : Claimed src opts f s a) : chooseWord src opts f s = .ok ⟨a,h⟩ := by
  rcases a with ⟨v,b⟩
  obtain ⟨hv,hb⟩ := h
  simp [chooseWord,marked_ok hv,stored_ok hb,Bind.bind,Except.bind,pure,Except.pure]

inductive Aligned (r : α → β → Prop) : List α → List β → Prop
  | nil : Aligned r [] []
  | cons : r a b → Aligned r as bs → Aligned r (a::as) (b::bs)

def writes (sites : List Site) (assignments : List Assignment) : Words :=
  List.zipWith (fun (s : Site) (a : Assignment) => (s.word,a.2)) sites assignments

def Useful (src : ByteArray) (opts : List Names) (frame : List Span := []) : Prop :=
  ∃ f sites aux ss assignments, (requirements src.size).run src = .ok (((f,sites),aux),ss) ∧
    Aligned (Claimed src opts f) sites assignments ∧ Licensed src (writes sites assignments) (frame ++ ss)

def assign (src : ByteArray) (opts : List Names) (f : Format) :
    (ss : List Site) → Except String {a // Aligned (Claimed src opts f) ss a}
  | [] => return ⟨[],.nil⟩
  | s::ss => do
    let ⟨a,h⟩ ← chooseWord src opts f s
    let ⟨as,hs⟩ ← assign src opts f ss
    return ⟨a::as,.cons h hs⟩

private theorem assign_claim (h : Aligned (Claimed src opts f) ss a) : assign src opts f ss = .ok ⟨a,h⟩ := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [assign,choose_claim head,ih,Bind.bind,Except.bind,pure,Except.pure]

theorem decoded (h : Aligned (Claimed src opts f) sites asgn)
    (realized : ∀ w ∈ writes sites asgn, w.1.bytes dst = w.2) :
    (sites.mapM (fun s => decode f s (s.word.bytes src)) = .ok (asgn.map Prod.fst)) ∧
    (sites.mapM (fun s => decode f s (s.word.bytes dst)) = .ok ((asgn.map Prod.fst).map (action opts))) := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s a ss more head _ ih =>
    have m := ih (fun w hw => realized w (List.mem_cons_of_mem _ hw))
    have word := realized (s.word,a.2) (List.mem_cons_self)
    simp [List.mapM_cons,head.1,word,claimed_target head,m.1,m.2,Bind.bind,Except.bind,pure,Except.pure]

def interpret (file : ByteArray) : Except String (List Value × VersionRequirements) := do
  let (((f,sites),aux),_) ← (requirements file.size).run file
  return (← sites.mapM fun s => decode f s (s.word.bytes file),aux)

def Effect (src dst : ByteArray) (opts : List Names) : Prop :=
  ∃ old aux, interpret src = .ok (old,aux) ∧ interpret dst = .ok (old.map (action opts),aux)

def setFramed (src : ByteArray) (opts : List Names) (frame : List Span) :
    Except String {dst // (Useful src opts frame ∧ Effect src dst opts) ∧
      (∀ s ∈ frame, s.bytes dst = s.bytes src) ∧ dst.size = src.size} := do
  let ⟨(((f,sites),aux),ss),shapeSrc⟩ ← marked ((requirements src.size).run src)
  let ⟨a,hs⟩ ← assign src opts f sites
  let ws := writes sites a
  if lic : Licensed src ws (frame ++ ss) then
    let out := emit src ws
    have shapeDst := (requirements src.size).replay (dst := out) shapeSrc (fun _ h => emit_read lic (List.mem_append_right _ h))
    have reads := decoded (src := src) hs (dst := out) (fun _ h => emit_word lic h)
    return ⟨out,⟨⟨f,sites,aux,ss,a,shapeSrc,hs,lic⟩,a.map Prod.fst,aux,by
      simp [interpret,shapeSrc,reads.1,Bind.bind,Except.bind,pure,Except.pure],by
      simp [interpret,out,shapeDst,reads.2,Bind.bind,Except.bind,pure,Except.pure]⟩,fun _ h => emit_read lic (List.mem_append_left _ h),emit_size⟩
  else throw "conflicting byte assignments or protected source reads"

theorem framed_useful (h : Useful src opts frame) : ∃ r, setFramed src opts frame = .ok r := by
  obtain ⟨f,sites,aux,ss,a,shapeSrc,hs,lic⟩ := h
  simp [setFramed,marked_ok shapeSrc,assign_claim hs,lic,Bind.bind,Except.bind,pure,Except.pure]

def set (src : ByteArray) (opts : List Names) : Except String {dst // Useful src opts ∧ Effect src dst opts} := do
  let r ← setFramed src opts []
  return ⟨r.val,r.property.1⟩

theorem useful (h : Useful src opts) : ∃ r, set src opts = .ok r := by
  obtain ⟨r,run⟩ := framed_useful h
  simp [set,run,Bind.bind,Except.bind,pure,Except.pure]

theorem accepts_iff : (set src opts).isOk ↔ Useful src opts := by
  constructor
  · intro h
    cases e : set src opts with
    | error err => simp [e,Except.isOk,Except.toBool] at h
    | ok r => exact r.property.1
  · intro h
    obtain ⟨r,run⟩ := useful h
    simp [run,Except.isOk,Except.toBool]

end Patchelf.Elf.StoredNeeded
