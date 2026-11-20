import NeededFootprint

namespace Patchelf.Research.UsefulStoredNeeded
open Elf ClassView NeededFootprint StoredNeeded

/-- Data words are read after the structural selector. The value in this template
    is replaced by the interpreted word before any semantic lookup. -/
abbrev Descriptor := Site

def scalar (f : Format) (s : Span) : Q Nat := do
  return f.read (← fetch s) 0 s.len

private def dynamicRows (f : Format) (pos : Nat) : Nat → Q (List (Nat × Span))
  | 0 => fail "unterminated dynamic table"
  | fuel+1 => do
    let tag ← scalar f (f.dynamic.locate .tag pos)
    if tag == 0 then return []
    return (tag,f.dynamic.locate .value pos) :: (← dynamicRows f (pos+f.dynamic.size) fuel)

private def versions (f : Format) (v : Span) (pos : Nat) : Nat → Q (List Span)
  | 0 => pure []
  | n+1 => do
    guardQ (pos+16 ≤ v.pos+v.len) "truncated version header"
    let next ← scalar f ⟨pos+12,4⟩
    guardQ (if n == 0 then next == 0 else next ≥ 16 && next%4 == 0) "version count or link differs"
    return ⟨pos+4,4⟩ :: (← versions f v (pos+next) n)

/-- Only actual header, PHT and SHT slices enter ClassView's metadata interpreter.
    All remaining bytes in the metadata buffer are zero; section bodies are fetched separately. -/
def select (size : Nat) : Q ((Format × List Descriptor) × Option Span) := do
  let hdr ← fetch ⟨0,64⟩
  guardQ (hdr[4]? == some 2 && hdr[5]? == some 1 && hdr.size == 64) "expected ELF64 LE"
  let f : Format := ⟨true,false⟩
  let h := f.field hdr f.header 0
  let ranges : List Span := [⟨h .phoff,h .phnum*h .phentsize⟩,⟨h .shoff,h .shnum*h .shentsize⟩]
  let mut metadata := hdr.copySlice 0 (ByteArray.mk (Array.replicate size 0)) 0 hdr.size
  for r in ranges do
    guardQ (r.within size) "invalid header table extent"
    let raw ← fetch r
    metadata := raw.copySlice 0 metadata r.pos raw.size
  let v ← liftE (view metadata)
  let di ← liftE (uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC")
  let ph := f.field metadata f.program (v.phBase di)
  let backing := fun va n => liftE (v.backing metadata va n)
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
  let needed := rows.filterMap fun (t,s) => if t == 1 then some (⟨false,s,0,rt,ds⟩ : Site) else none
  if rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) then
    let va ← coord 0x6ffffffe
    let count ← coord 0x6fffffff
    let vi ← liftE (uniqueIndex v.sections (fun s => s.kind == 0x6ffffffe && s.addr == va) "runtime-associated VERNEED")
    let some ver := v.sections[vi]? | fail "missing version table"
    guardQ (ver.file == (← backing va ver.file.len) && count > 0 && count ≤ ver.file.len/16 &&
      count == f.field metadata f.sectionTable (v.shBase vi) .info) "inconsistent version need extent"
    let vs ← linked vi
    let files ← versions f ver.file ver.file.pos count
    return ((f,needed ++ files.map (fun s => ⟨true,s,0,rt,vs⟩)),some ver.file)
  return ((f,needed),none)

def shape (size : Nat) : Q (Format × List Descriptor) := Prod.fst <$> select size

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

private def digits (f : Format) (bytes : List UInt8) := if f.msb then bytes.reverse else bytes

def encode (f : Format) (width value : Nat) : ByteArray := ⟨(digits f (word width value)).toArray⟩

def index (f : Format) (b : ByteArray) := unword (digits f b.data.toList)

theorem index_encode {f : Format} (fit : i < 256^width) : index f (encode f width i) = i := by
  cases h : f.msb <;> simp [index,encode,digits,h,unword_word _ _ fit]

def decode (f : Format) (s : Site) (word : ByteArray) : Except String Value :=
  match s.names (index f word) with
  | some names => .ok (s.version,names)
  | none => .error "invalid source string reference"

def observe (file : ByteArray) : Except String (List Value) := do
  let ((f,sites),_) ← (shape file.size).run file
  sites.mapM fun s => decode f s (s.word.bytes file)

end Patchelf.Research.UsefulStoredNeeded
