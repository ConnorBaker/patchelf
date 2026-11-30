import Init.Data.ByteArray.Lemmas
import Init.Data.Nat.Fold

namespace Editor.Header
open Std.Rco.HasRcoIntersection (intersection)

/-- Interpret base-256 digits, supplied least-significant first. -/
@[inline] def scalar (digit : Nat → UInt8) (width : Nat) : Nat :=
  width.foldRev (fun i _ value => (digit i).toNat + 256 * value) 0

theorem scalar_succ (digit : Nat → UInt8) (n : Nat) :
    scalar digit (n+1) = (digit 0).toNat + 256 * scalar (fun i => digit (i+1)) n := by
  unfold scalar
  rw [Nat.add_comm n 1, Nat.foldRev_add]
  simp [Nat.foldRev, Nat.add_comm 1]

theorem scalar_lt (digit : Nat → UInt8) (n : Nat) : scalar digit n < 256^n := by
  induction n generalizing digit with
  | zero => simp [scalar]
  | succ n ih =>
    have := (digit 0).toNat_lt
    have := ih (fun i => digit (i+1))
    rw [scalar_succ, Nat.pow_succ]
    omega

/-- Interpret an unsigned integer in file byte order with a whole-field bounds check. -/
def word (b : ByteArray) (offset width : Nat) (bigEndian : Bool := false) : Except String Nat :=
  if offset+width ≤ b.size then
    .ok (scalar (fun i => b[offset + (if bigEndian then width-1-i else i)]?.getD 0) width)
  else .error "truncated ELF field"

/-- File-level admission for the supported ET_EXEC and ET_DYN commands. -/
def check (b : ByteArray) : Except String Unit :=
  let byte := fun i : Nat => b.data[i]?
  let (lo,hi) := if byte 5 == some 2 then (17,16) else (16,17)
  if b.size < 52 then .error "missing ELF header"
  else if !(byte 0 == some 127 && byte 1 == some 69 && byte 2 == some 76 && byte 3 == some 70) then .error "not an ELF executable"
  else if byte 6 != some 1 then .error "unsupported ELF version"
  else if !(byte 4 == some 1 || byte 4 == some 2) then .error "ELF executable is not 32 or 64 bit"
  else if !(byte 5 == some 1 || byte 5 == some 2) then .error "unsupported ELF byte order"
  else if byte 4 == some 2 && b.size < 64 then .error "missing ELF header"
  else if byte hi == some 0 && (byte lo == some 2 || byte lo == some 3) then .ok ()
  else .error "wrong ELF type"

def osAbi (b : ByteArray) : Option UInt8 := b.data[7]?

def setOsAbi (b : ByteArray) (abi : UInt8) : ByteArray := ⟨b.data.setIfInBounds 7 abi⟩

theorem read_set (b : ByteArray) (abi : UInt8) (h : 7 < b.size) :
    osAbi (setOsAbi b abi) = some abi := Array.getElem?_setIfInBounds_self_of_lt h

theorem retained (b : ByteArray) (abi : UInt8) {i : Nat} (h : 7 ≠ i) :
    (setOsAbi b abi).data[i]? = b.data[i]? := Array.getElem?_setIfInBounds_ne h

theorem check_set (b : ByteArray) (abi : UInt8) :
    check (setOsAbi b abi) = check b := by
  unfold check
  cases flag : (b.data[5]? == some 2) <;>
    simp (disch := decide) only [setOsAbi, ByteArray.size, Array.size_setIfInBounds,
      Array.getElem?_setIfInBounds_ne, flag, Bool.false_eq_true, ↓reduceIte]

/-- The same public header check admits the result and its own ABI reader
    returns the requested value for every admitted source. -/
theorem admissible_set {src : ByteArray} (valid : check src = .ok ()) (abi : UInt8) :
    check (setOsAbi src abi) = .ok () ∧ osAbi (setOsAbi src abi) = some abi := by
  refine ⟨(check_set ..).trans valid, read_set _ _ ?_⟩
  by_cases small : src.size < 52
  · simp [check, small] at valid
  · omega

private def names : List (UInt8 × String) :=
  [(0,"System V"),(1,"HP-UX"),(2,"NetBSD"),(3,"Linux"),(4,"GNU Hurd"),(6,"Solaris"),
   (7,"AIX"),(8,"IRIX"),(9,"FreeBSD"),(10,"Tru64"),(12,"OpenBSD"),(13,"OpenVMS")]

def display (n : UInt8) : String :=
  (names.lookup n).getD ("0x" ++ n.toBitVec.toHex.toUpper)

def parseName (s : String) : Except String UInt8 :=
  let key := s.trimAscii.toString.toLower
  let aliases : List (String × UInt8) := [("system-v",0),("sysv",0),("gnu",3),("gnu-hurd",4),("hurd",4)]
  match (aliases ++ names.map (fun row => (String.toLower row.2,row.1))).lookup key with
  | some n => .ok n
  | none => .error "unrecognized OS ABI"

/-- A read-only byte sequence observed by its extent and half-open windows. -/
@[ext] structure View where
  size : Nat
  read : Nat → Nat → ByteArray

def View.source (b : ByteArray) : View := ⟨b.size,b.extract⟩
instance : Coe ByteArray View := ⟨View.source⟩

@[simp] theorem View.read_source (b : ByteArray) (i j : Nat) : (b : View).read i j = b.extract i j := rfl

structure Area where
  pos : Nat
  len : Nat
  deriving BEq

def Area.stop (s : Area) := s.pos + s.len
def Area.bytes (s : Area) (b : ByteArray) := b.extract s.pos s.stop
def View.area (v : View) (s : Area) := v.read s.pos s.stop
@[simp] theorem View.area_source (b : ByteArray) (a : Area) : (View.source b).area a = a.bytes b := rfl

def Area.overlaps (s t : Area) := s.len > 0 && t.len > 0 && s.pos < t.stop && t.pos < s.stop
def Area.covers (s t : Area) := s.pos ≤ t.pos && t.stop ≤ s.stop

structure Entry where
  base : Nat
  kind : Nat
  file : Area
  va : Nat
  extent : Nat
  info : Nat
  alignment : Nat
  nameIndex : Nat

def pageSizes := [4096,8192,16384,32768,65536]

def compatible (ps : Array Entry) (page : Nat) : Bool :=
  ps.all (fun p => p.kind != 1 || (p.extent == 0 && p.file.len == 0) || p.va % page == p.file.pos % page)

def pageOwner (ps : Array Entry) (page addr : Nat) :=
  ps.findRev? fun p => p.kind == 1 && p.extent > 0 &&
    p.va/page ≤ addr/page && addr/page ≤ (p.va+p.extent-1)/page

def fileOrigin (p : Entry) (page lo hi : Nat) : Option Nat := do
  guard (p.file.len > 0 && p.file.len ≤ p.extent && (p.file.len == p.extent || hi ≤ p.va+p.file.len))
  return p.file.pos/page*page + (lo - p.va/page*page)

/-- Permissions and file origin of a subrange within one selected page. -/
def filePage? (ps : Array Entry) (page lo hi : Nat) : Option (Nat × Nat) := do
  let p ← pageOwner ps page lo
  return (p.info, ← fileOrigin p page lo hi)

/-- The last LOAD mapping a page supplies its file bytes and permissions.
    A file-to-BSS transition can zero part of that final page. -/
def filePagesWith (ps : Array Entry) (page : Nat) (acceptFlags : Nat → Bool) (pos va len : Nat) : Bool := Id.run do
  for i in [va/page:(va+len-1)/page+1] do
    let ⟨lo,hi⟩ := intersection (va...(va+len)) ((i*page)...((i+1)*page))
    let some (flags,off) := filePage? ps page lo hi | return false
    unless acceptFlags flags && off == pos+(lo-va) do return false
  return true

/-- Unite occupied byte intervals in ascending address order. -/
def unionAreas (xs : List Area) : List Area := Id.run do
  let mut result := []
  for a in xs.mergeSort (fun a b => a.pos ≤ b.pos) do
    if a.len == 0 then continue
    match result with
    | prev :: tail =>
      if a.pos ≤ prev.stop then result := ⟨prev.pos,max prev.stop a.stop-prev.pos⟩ :: tail
      else result := a :: result
    | [] => result := [a]
  return result.reverse

/-- Project enrolled reads through the effective file mappings. A LOAD boundary
    changes the winning segment. Its file-to-BSS boundary ends file-backed reads.
    The traversal depends on the number of headers, including for very large BSS. -/
def fileReaders (ps : Array Entry) (memory : List Area) : List Area := Id.run do
  let mut spans := []
  for page in pageSizes do
    unless compatible ps page do continue
    let cuts := (ps.foldl (init := []) fun cuts p =>
      if p.kind == 1 && p.extent > 0 then
        p.va/page*page :: ((p.va+p.extent+page-1)/page*page) :: cuts else cuts).mergeSort
    for (a,b) in cuts.zip cuts.tail do
      if a == b then continue
      let some p := pageOwner ps page a | continue
      let endFile := if p.extent == p.file.len then b else min b (p.va+p.file.len)
      if endFile ≤ a then continue
      let some off := fileOrigin p page a endFile | continue
      for r in memory do
        let ⟨lo,hi⟩ := intersection (r.pos...r.stop) (a...endFile)
        if lo < hi then spans := ⟨off+(lo-a),hi-lo⟩ :: spans
  return unionAreas spans

def filePages (ps : Array Entry) (page flags pos va len : Nat) : Bool :=
  filePagesWith ps page (· == flags) pos va len

/-- The ELF identification bytes select the gABI record layout and byte order. -/
structure Format where
  wide : Bool
  big : Bool

def format (head : ByteArray) : Format := ⟨head[4]? == some 2, head[5]? == some 2⟩

def editFormat (head : ByteArray) : Bool := head[4]? == some 2 && head[5]? == some 1

def Format.pick (f : Format) (elf32 elf64 : Nat) := if f.wide then elf64 else elf32
def Format.width (f : Format) := f.pick 4 8
def Format.read (f : Format) (b : ByteArray) (offset width : Nat) := word b offset width f.big
def Format.headerSize (f : Format) := f.pick 52 64
def Format.stride (f : Format) (program : Bool) := if program then f.pick 32 56 else f.pick 40 64

/-- Wire offsets shared by program/section readers and metadata updates. -/
def Format.rowOffset (f : Format) (program : Bool) := if program then f.pick 4 8 else f.pick 16 24
def Format.rowAddress (f : Format) (program : Bool) := if program then f.pick 8 16 else f.pick 12 16
def Format.rowSize (f : Format) (program : Bool) := f.pick (if program then 16 else 20) 32
def Format.memorySize (f : Format) := f.pick 20 40
def Format.rowInfo (f : Format) (program : Bool) := f.pick 24 (if program then 4 else 40)
def Format.rowAlignment (f : Format) (program : Bool) := f.pick (if program then 28 else 32) 48
def Format.programFlags (f : Format) := f.rowInfo true
def Format.physical (f : Format) := f.pick 12 24
def Format.lowByte (f : Format) (width : Nat) := if f.big then width-1 else 0
def Format.limit (f : Format) := 256 ^ f.width

abbrev Writes := List (Nat × ByteArray)

def le (n : Nat) (width : Nat := 8) : ByteArray :=
  ⟨(Array.range width).map fun i => (n >>> (i*8)).toUInt8⟩

/-- Encode the low width bytes of a representable scalar in the ELF's byte order. -/
def Format.encode (f : Format) (value width : Nat) : ByteArray :=
  let raw := le value width
  if f.big then ⟨raw.data.reverse⟩ else raw

def Format.putWord (f : Format) (base offset value : Nat) : Nat × ByteArray :=
  (base+offset,f.encode value f.width)

def emit (src : ByteArray) (ws : Writes) : ByteArray :=
  ws.foldl (fun b (i,raw) => raw.copySlice 0 b i raw.size) src

/-- First aligned start disjoint from the occupied intervals, in increasing
    start order. Skipping to the end of an intersecting interval loses no fit. -/
def firstFree (ranges : List Area) (start align len : Nat) : Nat :=
  let align := max 1 align
  let up := fun n => (n+align-1)/align*align
  ranges.foldl (fun pos a => if a.overlaps ⟨pos,len⟩ then up a.stop else pos) (up start)

/-- A demanded byte must exist. It can keep its original value or use a write grant. -/
abbrev licensedByte (size : Nat) (cell : Nat → UInt8) (write : Nat → Bool) (i : Nat) (v : UInt8) :=
  i < size && (write i || cell i == v)

/-- Every part of a proposed write seen by another file reader already has
    the proposed value. Unchanged bytes within a changing field may be shared. -/
def preserves (src : ByteArray) (spans : List Area) (ws : Writes) : Bool :=
  ws.all fun (pos,raw) => spans.all fun a =>
    let ⟨lo,hi⟩ := intersection (pos...(pos+raw.size)) (a.pos...a.stop)
    lo ≥ hi || src.extract lo hi == raw.extract (lo-pos) (hi-pos)

/-- Original observed bytes of equal-width extent fields, by numeric significance. -/
def Format.observedWordMask (f : Format) (words reads : List Area) : Nat :=
  (List.range f.width).foldl (init := 0) fun m i =>
    let j := if f.big then f.width-1-i else i
    if words.any (fun w => reads.any (·.covers ⟨w.pos+j,1⟩)) then m ||| (255 <<< (8*i)) else m

def extentMatches (p : Entry) (mask len pos : Nat) :=
  ((pos+len-p.file.pos) &&& mask) == (p.file.len &&& mask)

structure Tail where
  pos : Nat
  va : Nat
  memory : Area
  writes : Writes

/-- Extend a readable LOAD within its last file-backed page. The old section can
    stay at its address if it ends at this LOAD's end. Every other placement copies
    the payload to aligned padding. The caller checks extra consumers of the bytes. -/
def readableTail? (src : ByteArray) (ps ss : Array Entry) (metadata : List Area)
    (old load : Entry) (len : Nat) (stay : Bool) (minimum : Nat := 0) (sameFlags : Bool := false) (append : Bool := false)
    (withinLoad : Bool := false) : Option Tail := do
  let inside := withinLoad && stay && load.file.covers ⟨old.file.pos,len⟩
  guard (load.kind == 1 && load.file.len > 0 && (inside || load.file.len == load.extent) && load.info &&& 4 != 0)
  let f := format src
  let align := max 1 old.alignment
  let pos := if stay then old.file.pos else (max minimum load.file.stop+align-1)/align*align
  let va := load.va+(pos-load.file.pos)
  guard (!stay || (load.file.covers old.file && (inside || old.file.stop == load.file.stop) && old.va == va))
  let stop := pos+len
  let size := stop-load.file.pos
  let start := if inside then old.file.stop else load.file.stop
  let extra : Area := ⟨start,stop-start⟩
  let memory : Area := ⟨load.va+(start-load.file.pos),extra.len⟩
  guard (start < stop && (stop ≤ src.size || (append && load.file.stop == src.size && pos == src.size)) && stop ≤ f.limit && size < f.limit && va % align == 0 &&
    load.va+size ≤ f.limit && (inside || (memory.pos-1)/4096 == (memory.stop-1)/4096) &&
    (extra.bytes src).data.all (· == 0) && metadata.all (!·.overlaps extra) &&
    ss.all (fun s => if s.kind == 8 then !memory.overlaps ⟨s.va,s.extent⟩ else !s.file.overlaps extra) &&
    ps.all (fun p => p.base == load.base || (!p.file.overlaps extra && !memory.overlaps ⟨p.va,p.extent⟩)))
  let fromLoad ← ps.find? fun p => p.kind == 1 && p.info &&& 4 != 0 && p.file.covers old.file &&
    p.va+(old.file.pos-p.file.pos) == old.va
  let accept := fun expected actual => if sameFlags then actual == expected else actual &&& 4 != 0
  guard (pageSizes.all fun page =>
    let original := compatible ps page && filePagesWith ps page (accept fromLoad.info) old.file.pos old.va old.file.len
    if original then filePagesWith ps page (accept load.info) pos va len else page != 4096)
  if inside then return ⟨pos,va,⟨0,0⟩,[]⟩
  return ⟨pos,va,memory,[f.putWord load.base (f.rowSize true) size, f.putWord load.base f.memorySize size]⟩

structure TableSpec where
  pos : Nat
  stride : Nat
  count : Nat

def tableSpec (head : ByteArray) (program : Bool) : Except String TableSpec := do
  let f := format head
  let descriptor := if program then f.pick 42 54 else f.pick 46 58
  let pos ← f.read head (if program then f.pick 28 32 else f.pick 32 40) f.width
  return ⟨pos,← f.read head descriptor 2,← f.read head (descriptor+2) 2⟩

/-- Program-row addresses depend only on the header and the file bound. -/
def programRows (head : ByteArray) (size : Nat) : Except String (Format × List Nat) := do
  Header.check head
  let f := Header.format head
  let t ← Header.tableSpec head true
  unless t.pos ≥ f.headerSize && t.stride == f.stride true && t.count < 65535 &&
    t.pos+t.count*t.stride ≤ size do throw "invalid program header table"
  return (f,(List.range t.count).map (fun i => t.pos+i*t.stride))

def withProgramTag (src : ByteArray) (f : Format) (bases : List Nat) (kind : Nat) :=
  bases.filter fun n => (f.read ((Area.mk n 4).bytes src) 0 4).toOption == some kind

/-- One field schema describes the representation of each observed row component.
    A byte reader uses its offset and width; a field correspondence may also use
    its projection from the interpreted row. -/
def entryOf (f : Format) (fileSize : Option Nat) (program : Bool) (base : Nat)
    (field : Nat → Nat → (Entry → Nat) → Except String Nat) : Except String Entry := do
  let kind ← field (if program then 0 else 4) 4 (·.kind)
  let pos ← field (f.rowOffset program) f.width (·.file.pos)
  let size ← field (f.rowSize program) f.width (·.file.len)
  let va ← field (f.rowAddress program) f.width (·.va)
  let extent ← if program then field f.memorySize f.width (·.extent) else pure size
  let info ← field (f.rowInfo program) 4 (·.info)
  let align ← field (f.rowAlignment program) f.width (·.alignment)
  unless (!program && kind == 8) || fileSize.all (pos+size ≤ ·) do throw "ELF extent exceeds file"
  let name ← if program then pure 0 else field 0 4 (·.nameIndex)
  return ⟨base,kind,⟨pos,size⟩,va,extent,info,align,name⟩

def readEntry (f : Format) (fileSize : Option Nat) (program : Bool) (base : Nat) (bytes : ByteArray)
    (rowStart : Nat := 0) : Except String Entry :=
  entryOf f fileSize program base fun off width _ => f.read bytes (rowStart+off) width

def entries (f : Format) (fileSize : Option Nat) (program : Bool) (spec : TableSpec) (bytes : ByteArray) :
    Except String (Area × Array Entry) := do
  let mut rows := #[]
  for i in [:spec.count] do
    let start := i*spec.stride
    rows := rows.push (← readEntry f fileSize program (spec.pos+start) bytes start)
  return (⟨spec.pos,spec.stride*spec.count⟩,rows)

def table (b : View) (head : ByteArray) (program : Bool) (bound := some b.size) : Except String (Area × Array Entry) := do
  let f := format head
  let t ← tableSpec head program
  unless t.stride == f.stride program && t.count > 0 && t.pos+t.stride*t.count ≤ b.size do
    throw "unsupported ELF table"
  entries f bound program t (b.read t.pos (t.pos+t.stride*t.count))

private def checkedDirectory (editing : Bool) (head : ByteArray) (read : Bool → Except String (Area × Array Entry)) := do
  check head
  if editing && !editFormat head then throw "dynamic editing requires little-endian ELF64"
  return (← read true, ← read false)

private def openDirectory (b : View) (editing : Bool) := checkedDirectory editing (b.read 0 64) (fun p => table b (b.read 0 64) p)

def readDirectory (b : View) := openDirectory b false
def directory (b : View) := openDirectory b true

/-- A field can be acquired without consulting any byte in the replaced window. -/
theorem Area.bytes_replace (s : Area) (pre old new post : ByteArray) (width : new.size = old.size)
    (away : s.stop ≤ pre.size ∨ pre.size+old.size ≤ s.pos) :
    s.bytes (pre ++ new ++ post) = s.bytes (pre ++ old ++ post) := by
  rcases away with h | h
  · rw [ByteArray.append_assoc,ByteArray.append_assoc]
    have zero (b : ByteArray) (i : Nat) : b.extract i 0 = ByteArray.empty := ByteArray.extract_eq_empty_iff.mpr (by simp)
    simp [Area.bytes,ByteArray.extract_append,Nat.sub_eq_zero_of_le h,zero]
  · have before (x : ByteArray) (same : x.size = old.size) :
        (pre ++ x).extract s.pos s.stop = ByteArray.empty := by
      apply ByteArray.extract_eq_empty_iff.mpr; simp [same]; omega
    simp only [Area.bytes,ByteArray.extract_append (as := pre ++ new),
      ByteArray.extract_append (as := pre ++ old),before new width,before old rfl,
      ByteArray.size_append,width]

/-- Both selectors are elected on the original header. No interpretation of the
    replacement bytes enters this source condition. -/
def directoryFree (b : ByteArray) (atFile length : Nat) : Bool :=
  64 ≤ atFile && [true,false].all fun program =>
    match tableSpec (b.extract 0 64) program with
    | .error _ => false
    | .ok t => t.pos+t.stride*t.count ≤ atFile || atFile+length ≤ t.pos

theorem table_replace (pre old new post : ByteArray) (width : new.size = old.size)
    (free : directoryFree (pre ++ old ++ post) pre.size old.size = true) (program : Bool) :
    table (pre ++ new ++ post) ((pre ++ new ++ post).extract 0 64) program =
      table (pre ++ old ++ post) ((pre ++ old ++ post).extract 0 64) program := by
  simp only [directoryFree,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at free
  have head := (Area.mk 0 64).bytes_replace pre old new post width (.inl free.1)
  change (pre ++ new ++ post).extract 0 64 = (pre ++ old ++ post).extract 0 64 at head
  rw [head]
  unfold table
  cases h : tableSpec ((pre ++ old ++ post).extract 0 64) program with
  | error => rfl
  | ok t =>
    have disjoint := free.2 program (by cases program <;> simp)
    simp only [h,Bool.or_eq_true,decide_eq_true_eq] at disjoint
    have bytes := (Area.mk t.pos (t.stride*t.count)).bytes_replace pre old new post width disjoint
    simp only [Area.bytes,Area.stop] at bytes
    simp only [bind,Except.bind,View.source,ByteArray.size_append,width,bytes]

theorem directoryFrame (editing : Bool) (pre old new post : ByteArray) (width : new.size = old.size)
    (free : directoryFree (pre ++ old ++ post) pre.size old.size = true) :
    openDirectory (pre ++ new ++ post) editing = openDirectory (pre ++ old ++ post) editing := by
  have afterHead : 64 ≤ pre.size := (Bool.and_eq_true_iff.mp free).1 |> of_decide_eq_true
  have head := (Area.mk 0 64).bytes_replace pre old new post width (.inl afterHead)
  change (pre ++ new ++ post).extract 0 64 = (pre ++ old ++ post).extract 0 64 at head
  apply congr (congrArg (checkedDirectory editing) head)
  funext p
  exact table_replace pre old new post width free p

theorem directory_replace (pre old new post : ByteArray) (width : new.size = old.size)
    (free : directoryFree (pre ++ old ++ post) pre.size old.size = true) :
    directory (pre ++ new ++ post) = directory (pre ++ old ++ post) :=
  directoryFrame true pre old new post width free

theorem splitWrite (src raw : ByteArray) (i : Nat) (bound : i+raw.size ≤ src.size) :
    ∃ pre old post : ByteArray, pre.size = i ∧ old.size = raw.size ∧
      pre ++ old ++ post = src ∧ pre ++ raw ++ post = raw.copySlice 0 src i raw.size := by
  refine ⟨src.extract 0 i, src.extract i (i+raw.size), src.extract (i+raw.size) src.size, ?_, ?_, ?_, ?_⟩
  · simp [ByteArray.size_extract]; omega
  · simp [ByteArray.size_extract,Nat.min_eq_left bound]
  · simp [Nat.max_eq_right bound]
  · simp [ByteArray.copySlice_eq_append]

/-- Any in-bounds fixed-width overwrite, using the actual file writer. -/
theorem directory_write (src raw : ByteArray) (i : Nat) (bound : i+raw.size ≤ src.size)
    (free : directoryFree src i raw.size = true) :
    directory (raw.copySlice 0 src i raw.size) = directory src := by
  obtain ⟨pre,old,post,start,width,rfl,emitted⟩ := splitWrite src raw i bound
  rw [← emitted]
  exact directory_replace _ _ _ _ width.symm (by simpa only [start,width] using free)

end Editor.Header
