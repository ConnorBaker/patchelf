import Editor.Header
import Init.Data.UInt.Bitwise

namespace Editor.Stack

open Header (Area Format TableSpec)
private abbrev E := Except String
private def tag := 0x6474e551

/-- Reading the stack flag needs the program table and none of its payloads. -/
def layout (head : ByteArray) (size : Nat) : E (Format × List Nat) := do
  Header.check head
  let f := Header.format head
  let t ← Header.tableSpec head true
  unless t.pos ≥ f.headerSize && t.stride == f.stride true && t.count < 65535 &&
    t.pos+t.count*t.stride ≤ size do throw "invalid program header table"
  return (f,(List.range t.count).map (fun i => t.pos+i*t.stride))

def withTag (src : ByteArray) (f : Format) (bases : List Nat) (kind : Nat) :=
  bases.filter fun n => (f.read ((Area.mk n 4).bytes src) 0 4).toOption == some kind

def byteOffset (f : Format) (base : Nat) := base + f.programFlags + (if f.big then 3 else 0)
def bit (x : UInt8) := x.toBitVec.getLsbD 0
private def flagsByte (src : ByteArray) (i : Nat) := src.data[i]?.getD 0

def read (src : ByteArray) : E (Option Bool) := do
  let (f,bases) ← layout (src.extract 0 64) src.size
  return (withTag src f bases tag).head?.map (fun n => bit (flagsByte src (byteOffset f n)))

private def changeByte (x : UInt8) (want : Bool) :=
  if want then x ||| 1 else x &&& ~~~1

private def write (src : ByteArray) (i : Nat) (want : Bool) : ByteArray :=
  ⟨src.data.setIfInBounds i (changeByte (flagsByte src i) want)⟩

private def fill (src : ByteArray) (f : Format) (base : Nat) (want : Bool) : E ByteArray := do
  let row : Area := ⟨base,f.stride true⟩
  let (p,s) ← Header.readDirectory src
  unless (row.bytes src).data.all (· == 0) && !row.overlaps s.1 &&
    s.2.all (fun r => r.kind == 8 || !row.overlaps r.file) &&
    p.2.all (fun r => r.kind == 1 || (r.kind == 6 && r.file == p.1) || !row.overlaps r.file)
    do throw "occupied spare program header"
  let kind := Header.le tag 4
  let raw := if f.big then ByteArray.mk kind.data.reverse else kind
  let pos := base+f.pick 28 48+(if f.big then f.width-1 else 0)
  return Header.emit src [(base,raw),(byteOffset f base,⟨#[if want then 7 else 6]⟩),(pos,⟨#[1]⟩)]

def set (src : ByteArray) (want : Bool) : E ByteArray := do
  let (f,bases) ← layout (src.extract 0 64) src.size
  match withTag src f bases tag with
  | [] =>
    let some base := (withTag src f bases 0).find? (fun n =>
      ((Area.mk n (f.stride true)).bytes src).data.all (· == 0)) | throw "no spare program header for GNU_STACK"
    fill src f base want
  | first :: rest =>
    let out := write src (byteOffset f first) want
    -- Upstream reports the first stack marker. Linux applies the last one.
    return (rest.getLast?.map (fun last => write out (byteOffset f last) want)).getD out

private theorem outside (b : ByteArray) (i : Nat) (x : UInt8) (a : Area)
    (bound : i < b.size) (away : i < a.pos ∨ a.stop ≤ i) :
    a.bytes ⟨b.data.setIfInBounds i x⟩ = a.bytes b := by
  have h : i < b.data.size := bound
  apply ByteArray.ext
  simp only [Area.bytes,ByteArray.data_extract]
  rw [show b.data.setIfInBounds i x = b.data.set i x h by simp [Array.setIfInBounds,bound]]
  rw [Array.extract_set]
  split <;> (first | rfl | rw [dif_neg (by omega)])

/-- One originally elected stack row, with its flags byte outside the election
    fields, suffices for the actual edit and fresh query on both ELF classes/orders. -/
theorem set_present {src : ByteArray} {f : Format} {bases : List Nat} {row : Nat}
    (header : layout (src.extract 0 64) src.size = .ok (f,bases))
    (selected : withTag src f bases tag = [row]) (want : Bool)
    (bound : byteOffset f row < src.size) (headFree : 64 ≤ byteOffset f row)
    (tagsFree : ∀ n ∈ bases, byteOffset f row < n ∨ n+4 ≤ byteOffset f row) :
    ∃ out, set src want = .ok out ∧ read out = .ok (some want) := by
  let i := byteOffset f row
  let out := write src i want
  have hd := outside src i (changeByte (flagsByte src i) want) ⟨0,64⟩ bound (.inr headFree)
  change out.extract 0 64 = src.extract 0 64 at hd
  have sz : out.size = src.size := by
    change (src.data.setIfInBounds i _).size = src.data.size
    exact Array.size_setIfInBounds
  have names : withTag out f bases tag = withTag src f bases tag := by
    apply List.filter_congr
    intro n mem
    rw [show (Area.mk n 4).bytes out = (Area.mk n 4).bytes src from outside _ _ _ _ bound (tagsFree n mem)]
  refine ⟨out,by simp [set,header,selected,out,i,Bind.bind,Except.bind,pure,Except.pure],?_⟩
  have val : flagsByte out i = changeByte (flagsByte src i) want := by
    exact congrArg (fun o : Option UInt8 => o.getD 0) (Array.getElem?_setIfInBounds_self_of_lt (show i < src.data.size from bound))
  have eq : bit (flagsByte out i) = want := by rw [val]; cases want <;> simp [bit,changeByte]
  simpa [read,hd,sz,header,names,selected,i,Bind.bind,Except.bind,pure,Except.pure] using eq

end Editor.Stack
