import InterpUseful
namespace Patchelf.Elf.ClassView.InterpUseful
deriving instance DecidableEq for Span, Segment, Format

private def observed (x : Except String α) : Except String {y // x = .ok y} :=
  match x with | .error e => .error e | .ok y => .ok ⟨y,rfl⟩

def selected (x : Option α) (err : String) : Except String {y // x = some y} :=
  match x with | none => .error err | some y => .ok ⟨y,rfl⟩

def fact (p : Prop) [Decidable p] (error : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error error

structure Qualified (src path : ByteArray) where
  v : View
  s : Section
  names : Section
  p : Segment
  source : Source src path v s names p

def check (src path : ByteArray) : Except String (Qualified src path) := do
  let ⟨v,hv⟩ ← observed (view src)
  let ⟨f,hf⟩ ← observed (identify src)
  let ⟨fmt⟩ ← fact (f = v.format) "format"
  let ⟨s,hs⟩ ← observed (v.section src ".interp")
  let ⟨names,hn⟩ ← selected v.sections[v.names]? "names"
  let ⟨p,hp⟩ ← selected (v.segments.find? (·.kind == 3)) "interp segment"
  let ⟨hu⟩ ← fact (v.segments.filter (·.kind == 3) = #[p]) "unique"
  let ⟨changed⟩ ← fact ((s.file.bytes src == path.push 0) = false) "unchanged"
  let ⟨old⟩ ← fact ((s.kind == 1 && (v.sections.filter (· == s)).size == 1 &&
    s.file == p.file && path.size < s.file.len) = true) "storage"
  let ⟨shared⟩ ← fact (s.file = p.file) "split"
  let ⟨safe⟩ ← fact ((!v.ehdr.overlaps s.file && !v.pht.overlaps s.file && !v.sht.overlaps s.file &&
      v.exclusive s.file (some s) (some p)) = true) "protected"
  let ⟨licensed⟩ ← fact (StoredNeeded.Licensed src (words s.file path)
    (names.file :: DormantFrame.footprint src v.format)) "licensed"
  let ⟨len⟩ ← fact (2 ≤ s.file.len ∧ s.file.len ≤ 4096) "size"
  let ⟨stop⟩ ← fact ((payload s.file path)[s.file.len-1]? = some 0) "terminal"
  let ⟨wanted⟩ ← fact ((StringTable.mk (payload s.file path)).lookup 0 = some (InterpSection.visible path)) "path"
  return ⟨v,s,names,p,⟨hv,hf.trans (congrArg Except.ok fmt),hs,hn,hp,hu,changed,old,shared,safe,licensed,len,stop,wanted⟩⟩
end Patchelf.Elf.ClassView.InterpUseful
