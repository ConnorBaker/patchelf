import ElfTheory.FirstPath
import ElfTheory.Interpreter

namespace PairPlacement
open ElfTheory Editor Editor.Header

/-- Three coordinates shared by a file-backed ELF section and a segment. -/
def entryWords (f : Format) (s : Entry) (pg : Bool) (pos va len : Nat) : Writes :=
  [f.putWord s.base (f.rowAddress pg) va, f.putWord s.base (f.rowOffset pg) pos,
   f.putWord s.base (f.rowSize pg) len]

structure Built (src : ByteArray) where
  writes : Writes
  held : List Area
  bounds : held.all (·.stop ≤ src.size)
  allowed : preserves src held writes

theorem Built.keeps {src : ByteArray} (b : Built src) {a : Area} (h : a ∈ b.held) :
    a.bytes (emit src b.writes) = a.bytes src :=
  OldStorage.emit_keeps _ _ _ _ b.allowed h (of_decide_eq_true (List.all_eq_true.mp b.bounds a h))

def installed (beforeBytes pool packet : ByteArray) := beforeBytes ++ (pool ++ packet)

/-- Reading a complete concatenation gives both readings on the original file. -/
theorem split_stored (file : ByteArray) (at_ : Nat) (left right : ByteArray)
    (stored : (Area.mk at_ (left ++ right).size).bytes file = left ++ right) :
    (Area.mk at_ left.size).bytes file = left ∧ (Area.mk (at_+left.size) right.size).bytes file = right := by
  have part (i : Nat) (b : ByteArray) (fits : i+b.size ≤ (left ++ right).size)
      (read : (left ++ right).extract i (i+b.size) = b) : (Area.mk (at_+i) b.size).bytes file = b := by
    have h := congrArg (fun a : ByteArray => a.extract i (i+b.size)) stored
    simp only [Area.bytes,Area.stop,ByteArray.extract_extract,Nat.min_eq_left (show at_+i+b.size ≤ at_+(left++right).size by omega),
      ← Nat.add_assoc,read] at h
    exact h
  constructor
  · simpa using part 0 left (by simp) (ByteArray.extract_append_eq_left (by simp))
  · exact part _ right (by simp) (ByteArray.extract_append_eq_right rfl (by simp))

/-- Use the selected EOF/DYNAMIC schedule itself to read both bodies and the surviving tail. -/
theorem published_parts (src rows beforeBytes pool packet tail : ByteArray) (pos : Nat) (metadata : Writes)
    (room : pos+rows.size ≤ src.size) (bounded : ∀ w ∈ metadata, w.1+w.2.size ≤ src.size) :
    let out := emit src (metadata ++ [(src.size,installed beforeBytes pool packet ++ tail),(pos,rows)])
    (Area.mk pos rows.size).bytes out = rows ∧
      (Area.mk (src.size+beforeBytes.size) pool.size).bytes out = pool ∧
      (Area.mk (src.size+beforeBytes.size+pool.size) packet.size).bytes out = packet ∧
      (Area.mk (src.size+(installed beforeBytes pool packet).size) tail.size).bytes out = tail := by
  obtain ⟨dynamic,stored,_⟩ := FirstPathSource.installed src rows (installed beforeBytes pool packet ++ tail) pos metadata room bounded
  obtain ⟨body,old⟩ := split_stored _ _ _ _ stored
  obtain ⟨_,pair⟩ := split_stored _ _ beforeBytes (pool ++ packet) body
  obtain ⟨names,interp⟩ := split_stored _ _ pool packet pair
  exact ⟨dynamic,names,interp,old⟩

/-- Compare fixed-directory offers on unmarked MIPS O32 inputs. The caller supplies the
    permitted segment width; its counted section always includes exactly one terminator.
    The result certifies the acquired original file areas. The normal legacy editors
    and independent file readers provide separate observations of the emitted bytes. -/
def packet (src path interp : ByteArray) (extra : List Area) (widthOf : Nat → Nat → Nat) : Option (Built src) := do
  let (o,pool) ← FirstPath.original? src path
  let g := o.root
  let f := g.f
  let raw := interp.push 0
  guard (!interp.isEmpty && !interp.data.contains 0 && raw.size ≤ 4096)
  let width := pool.file.len + path.size + 1
  let s ← (Section.site src ".interp".toUTF8).toOption
  let ix ← g.sections.findIdx? (·.base == s.entry.base)
  let [ph] := g.programs.toList.filter (·.kind == 3) | none
  let segmentSize := widthOf raw.size ph.file.len
  guard (raw.size ≤ segmentSize && segmentSize ≤ 4096)
  let packet := raw ++ ByteArray.mk (Array.replicate (segmentSize-raw.size) 0)
  let size := width + packet.size
  let tail ← FirstPath.terminal g.sections pool
  let table := g.named.file.bytes src
  let (0,term) ← (Dynamic.Named.cellAt f table o.rows.length).toOption | none
  (List.range g.programs.size).findSome? fun idx => do
    let pos ← ExtendedLoad.start? src g.programs idx pool.alignment size
    let loc ← ExtendedLoad.offer? src g.programs idx pos size
    guard (s.entry.file == ph.file && s.entry.va == ph.va && tail.va == 0 &&
      tail.base != s.entry.base && (pos + size) % max 1 tail.alignment == 0)
    let va := loc.va
    let interpPos := pos + width
    let interpVA := va + width
    let physical ← (f.read src (loc.old.base + f.physical) f.width).toOption
    let interpPA := physical + (interpVA - loc.old.va)
    guard (interpPA < f.limit)
    let syms ← (Dynamic.sectionSymbolFields src g.sections pool g.named.info va width).toOption
    let interpSyms ← (Dynamic.sectionSymbolFields src g.sections s.entry ix interpVA raw.size [] (some raw)).toOption
    let poolBytes := pool.file.bytes src ++ path.push 0
    let rows := FirstPathSource.active o.rows va width pool.file.len ++ [(0,term)]
    let writes := loc.writes ++ entryWords f pool false pos va width ++
      [f.putWord tail.base (f.rowOffset false) (pos+size)] ++ syms ++
      entryWords f s.entry false interpPos interpVA raw.size ++ entryWords f ph true interpPos interpVA packet.size ++
      [f.putWord ph.base f.memorySize packet.size,f.putWord ph.base f.physical interpPA] ++ interpSyms ++
      [(src.size,installed (ByteArray.mk (Array.replicate (pos-src.size) 0)) poolBytes packet ++ tail.file.bytes src),
       (g.named.file.pos, DynamicRows.write f table rows)]
    let sites := writes.map fun (pos,bytes) => Area.mk pos bytes.size
    let enrolled ← FirstPathO32.protect? src g o.rows loc.programs sites
    let explicit ← LoadMapping.originalFiles? src g.programs g.pages extra
    let held := enrolled ++ explicit
    if paid : held.all (·.stop ≤ src.size) ∧ preserves src held writes then
      return ⟨writes,held,paid.1,paid.2⟩
    none

/-- A source discriminator. Only the low byte of the original declared size survives. -/
def extendsLowByte (body original : Nat) := body + (original + 256 - body % 256) % 256

theorem extendsLowByte_least (body original : Nat) :
    body ≤ extendsLowByte body original ∧ extendsLowByte body original % 256 = original % 256 ∧
    ∀ m, body ≤ m → m % 256 = original % 256 → extendsLowByte body original ≤ m := by
  unfold extendsLowByte
  refine ⟨by omega,by omega,?_⟩
  intro m ge same
  omega

theorem kernel_fits {C : Type} {field : Interpreter.Field C} {file : C → UInt8} {path : List UInt8}
    (reading : field.read file = some path) : path.length ≤ field.body.length := by
  obtain ⟨ds,req,_⟩ := (Interpreter.read_iff field file path).mp reading
  unfold Interpreter.Field.requirements at req
  split at req <;> simp_all

end PairPlacement
