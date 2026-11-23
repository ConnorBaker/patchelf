import Init.Data.ByteArray.Lemmas

namespace Editor.Header

/-- Interpret an unsigned integer in file byte order with a whole-field bounds check. -/
def word (b : ByteArray) (offset width : Nat) (bigEndian : Bool := false) : Except String Nat := do
  if offset + width > b.size then throw "truncated ELF field"
  let mut value := 0
  for i in [:width] do
    let j := if bigEndian then i else width - 1 - i
    value := value * 256 + b[offset + j]!.toNat
  return value

private def identified (b : ByteArray) : Bool :=
  let atByte := fun i : Nat => b.data[i]?
  atByte 0 == some 127 && atByte 1 == some 69 && atByte 2 == some 76 &&
    atByte 3 == some 70 && (atByte 4 == some 1 || atByte 4 == some 2) &&
    (atByte 5 == some 1 || atByte 5 == some 2) && atByte 6 == some 1

/-- File-level admission for the supported ET_EXEC and ET_DYN commands. -/
def check (b : ByteArray) : Except String Unit :=
  if !identified b then .error "invalid ELF identification"
  else if b.size < (if b.data[4]? == some 1 then 52 else 64) then .error "truncated ELF header"
  else
    let (lo,hi) := if b.data[5]? == some 2 then (17,16) else (16,17)
    if b.data[hi]? == some 0 && (b.data[lo]? == some 2 || b.data[lo]? == some 3) then .ok ()
    else .error "expected an executable or shared object"

def osAbi (b : ByteArray) : Option UInt8 := b.data[7]?

def setOsAbi (b : ByteArray) (abi : UInt8) : ByteArray := ⟨b.data.setIfInBounds 7 abi⟩

theorem read_set (b : ByteArray) (abi : UInt8) (h : 7 < b.size) :
    osAbi (setOsAbi b abi) = some abi := Array.getElem?_setIfInBounds_self_of_lt h

theorem retained (b : ByteArray) (abi : UInt8) {i : Nat} (h : 7 ≠ i) :
    (setOsAbi b abi).data[i]? = b.data[i]? := Array.getElem?_setIfInBounds_ne h

theorem check_set (b : ByteArray) (abi : UInt8) :
    check (setOsAbi b abi) = check b := by
  unfold check identified
  cases flag : (b.data[5]? == some 2) <;>
    simp (disch := decide) only [setOsAbi, ByteArray.size, Array.size_setIfInBounds,
      Array.getElem?_setIfInBounds_ne, flag, Bool.false_eq_true, ↓reduceIte]

/-- The same public header check admits the result and its own ABI reader
    returns the requested value for every admitted source. -/
theorem admissible_set {src : ByteArray} (valid : check src = .ok ()) (abi : UInt8) :
    check (setOsAbi src abi) = .ok () ∧ osAbi (setOsAbi src abi) = some abi := by
  refine ⟨(check_set ..).trans valid, read_set _ _ ?_⟩
  apply Classical.byContradiction
  intro short
  have small : src.size < (if src.data[4]? = some 1 then 52 else 64) := by split <;> omega
  cases id : identified src <;> simp [check, id, small] at valid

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

structure Area where
  pos : Nat
  len : Nat
  deriving BEq

def Area.stop (s : Area) := s.pos + s.len
def Area.bytes (s : Area) (b : ByteArray) := b.extract s.pos s.stop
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

/-- The last LOAD mapping a page supplies its file bytes and permissions.
    A file-to-BSS transition can zero part of that final page. -/
def filePages (ps : Array Entry) (page flags pos va len : Nat) : Bool := Id.run do
  for i in [va/page:(va+len-1)/page+1] do
    let some p := ps.findRev? (fun p => p.kind == 1 && p.extent > 0 &&
      p.va/page ≤ i && i ≤ (p.va+p.extent-1)/page) | return false
    let first := max va (i*page)
    let stop := min (va+len) ((i+1)*page)
    unless p.info == flags && p.file.len > 0 && p.file.len ≤ p.extent &&
      p.file.pos/page*page + (first - p.va/page*page) == pos+(first-va) &&
      (p.file.len == p.extent || stop ≤ p.va+p.file.len) do return false
  return true

structure TableSpec where
  pos : Nat
  stride : Nat
  count : Nat

def tableSpec (head : ByteArray) (program : Bool) : Except String TableSpec := do
  let w := word head
  let pos ← w (if program then 32 else 40) 8
  let stride ← w (if program then 54 else 58) 2
  let count ← w (if program then 56 else 60) 2
  return ⟨pos,stride,count⟩

private def entries (sizeOfFile : Nat) (program : Bool) (spec : TableSpec) (bytes : ByteArray) :
    Except String (Area × Array Entry) := do
  let ⟨pos,stride,count⟩ := spec
  let area : Area := ⟨pos,stride*count⟩
  let mut rows := #[]
  for i in [:count] do
    let base := i*stride
    let field := fun (offset width : Nat) => word bytes (base+offset) width
    let kind ← field (if program then 0 else 4) 4
    let atFile ← field (if program then 8 else 24) 8
    let size ← field 32 8
    let va ← field 16 8
    let extent ← if program then field 40 8 else pure size
    let info ← field (if program then 4 else 40) 4
    let alignment ← field 48 8
    if !((!program && kind == 8) || atFile+size ≤ sizeOfFile) then throw "ELF extent exceeds file"
    rows := rows.push ⟨pos+base,kind,⟨atFile,size⟩,va,extent,info,alignment⟩
  return (area,rows)

def table (b head : ByteArray) (program : Bool) : Except String (Area × Array Entry) := do
  let t ← tableSpec head program
  unless t.stride == (if program then 56 else 64) && t.count > 0 && t.pos+t.stride*t.count ≤ b.size do
    throw "unsupported ELF table"
  entries b.size program t (b.extract t.pos (t.pos+t.stride*t.count))

def directory (b : ByteArray) : Except String ((Area × Array Entry) × (Area × Array Entry)) := do
  let head := b.extract 0 64
  check head
  unless head[4]? == some 2 && head[5]? == some 1 do
    throw "dynamic editing requires little-endian ELF64"
  return (← table b head true, ← table b head false)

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
    simp only [bind,Except.bind,ByteArray.size_append,width,bytes]

theorem directory_replace (pre old new post : ByteArray) (width : new.size = old.size)
    (free : directoryFree (pre ++ old ++ post) pre.size old.size = true) :
    directory (pre ++ new ++ post) = directory (pre ++ old ++ post) := by
  have afterHead : 64 ≤ pre.size := (Bool.and_eq_true_iff.mp free).1 |> of_decide_eq_true
  have head := (Area.mk 0 64).bytes_replace pre old new post width (.inl afterHead)
  change (pre ++ new ++ post).extract 0 64 = (pre ++ old ++ post).extract 0 64 at head
  simp only [directory, table_replace pre old new post width free]
  rw [head]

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
