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

end Editor.Header
