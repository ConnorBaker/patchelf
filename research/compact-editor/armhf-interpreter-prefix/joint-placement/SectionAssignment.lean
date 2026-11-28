import ElfPairExtentProof
import Editor.Interpreter

namespace SectionAssignment
open Editor Editor.Header ElfTheory

/-- Apply the kernel's actual field interpretation to a section's complete bytes
    when a later consumer binds that section to PT_INTERP. -/
def rebound (raw : ByteArray) : Option (List UInt8) :=
  let last := raw.size-1
  let field : ElfTheory.Interpreter.Field Nat := ⟨(List.range last).map Sum.inl, .inl last⟩
  field.read fun i => raw[i]?.getD 0

def agrees (kernelNext : Bool) (raw name : ByteArray) :=
  Interpreter.counted raw == name && (!kernelNext || rebound raw == some name.data.toList)

theorem share_iff (old name : ByteArray) :
    (∃ raw, Interpreter.counted raw = name ∧ raw = old) ↔ Interpreter.counted old = name := by simp

theorem share_next_iff (kernelNext : Bool) (old name : ByteArray) :
    (∃ raw, Interpreter.counted raw = name ∧ (kernelNext → rebound raw = some name.data.toList) ∧
      raw = old) ↔ agrees kernelNext old name := by cases kernelNext <;> simp [agrees]

/-- Only a distinct, nonempty key already bounded by the section name table is a resource. -/
def spareKey? (keys : List ByteArray) (pool : ByteArray) :=
  (List.range pool.size).find? fun i => (StringPool.lookup pool i).toOption.any fun k =>
    !k.isEmpty && !keys.contains k

theorem spareKey_valid (found : spareKey? keys pool = some i) :
    ∃ key, StringPool.lookup pool i = .ok key ∧ !key.isEmpty ∧ key ∉ keys ∧ i+key.size+1 ≤ pool.size := by
  have hit := List.find?_some (show (List.range pool.size).find? _ = some i from found)
  cases h : StringPool.lookup pool i with
  | error e => simp [h,Except.toOption,Option.any] at hit
  | ok key =>
    have properties : !key.isEmpty ∧ key ∉ keys := by simpa [h,Except.toOption,Option.any] using hit
    exact ⟨key,rfl,properties.1,properties.2,by simpa [Nat.add_assoc] using (StringPool.lookup_wire h).1⟩

/-- Enumerate the st_shndx subscribers of the old section. The grant in this
    experiment assigns its local static section symbols to the named section. -/
private def owners? (src : ByteArray) (s : ElfPairExtent.Source src) : Option (List Nat) := do
  let f := s.original.root.f
  let mut cells := []
  for sec in s.original.root.sections do
    if sec.kind != 2 && sec.kind != 11 then continue
    let stride := f.pick 16 24
    guard ((← (f.read src (sec.base+f.pick 36 56) f.width).toOption) == stride && sec.file.len%stride == 0)
    for i in [:sec.file.len/stride] do
      let cell := sec.file.pos+i*stride
      let index ← (f.read src (cell+f.pick 14 6) 2).toOption
      guard (index != 0xffff)
      if index == s.ordinal then
        guard (sec.kind == 2 && (← (f.read src (cell+f.pick 12 4) 1).toOption) == 3)
        cells := cell :: cells
  return cells

structure Assignment (src path interp : ByteArray) where
  base : ElfPairExtent.Built src path interp
  edits : Writes
  oldName : Option Area

abbrev Assignment.writes (a : Assignment src path interp) := a.base.writes ++ a.edits
abbrev Assignment.file (a : Assignment src path interp) := emit src a.writes
def Assignment.wire (a : Assignment src path interp) : Area :=
  ⟨src.size+a.base.plan.before.size+a.base.plan.pool.size,(interp.push 0).size⟩

/-- Generate the directory edits from the original roles and the underlying
    name/pool placement. Growth is granted in bytes beyond the base proposal. -/
def assignment? (src path interp : ByteArray) (extraRoom : Nat) (held : List Area) (kernelNext := false) : Option (Assignment src path interp) := do
  let s ← ElfPairExtent.acquire src path interp
  let b ← ElfPairExtent.proposals src path interp s
  let f := s.original.root.f
  let ss := s.original.root.sections
  let row := s.interpSection
  let staged := emit src b.writes
  let old := row.file.bytes src
  let shared := row.kind == 7 && agrees kernelNext old interp
  let directory : Option Writes := do
    if row.kind != 7 then return []
    let cells ← owners? src s
    let stride := f.stride false
    let a : Area := ⟨row.base,stride⟩
    if shared then
      -- Keep the entire NOTE and its old relative symbols, including an ignored final byte.
      return (row.base,a.bytes src) :: cells.map fun c =>
        let p := c+f.pick 4 8
        (p,(Area.mk p f.width).bytes src)
    let keys ← ((FirstPath.labelDirectory src.size).run.run src).toOption
    guard keys.Nodup
    let pool ← (Section.stringTable src ss).toOption
    let key ← spareKey? keys (pool.file.bytes src)
    let spec ← (tableSpec src false).toOption
    let i := ss.size
    guard (spec.count == i && i+1 < 0xff00 && spec.stride == stride && row.base == spec.pos+s.ordinal*stride)
    let keep := emit (a.bytes src) [(0,f.encode key 4)]
    let named := emit (a.bytes staged) [(4,f.encode 1 4)]
    let table := (Area.mk spec.pos (i*stride)).bytes staged
    let rows := emit table [(s.ordinal*stride,keep)] ++ named
    let pos := firstFree [] staged.size f.width rows.size
    guard (pos-staged.size+rows.size ≤ extraRoom && pos+rows.size ≤ f.limit)
    let padding : ByteArray := ⟨Array.replicate (pos-staged.size) 0⟩
    let owners := cells.map fun c => (c+f.pick 14 6,f.encode i 2)
    return owners ++ [f.putWord 0 (f.pick 32 40) pos,(f.pick 48 60,f.encode (i+1) 2),(staged.size,padding ++ rows)]
  let edits ← directory
  let writes := b.writes ++ edits
  guard ((held++b.held).all (·.stop ≤ src.size) && preserves src (held++b.held) writes)
  return ⟨b,edits,if shared then some row.file else none⟩

end SectionAssignment
