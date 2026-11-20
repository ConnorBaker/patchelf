module
public import Patchelf.Elf.StoredRunpathReader
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView.StoredRunpath

/-- Resource for one more linked record, inside the unchanged runtime table.
The complete original string pool and every existing record remain untouched. -/
def capacityGates (src : ByteArray) (r : Read) : Bool :=
  let h := r.head
  let stride := h.v.format.dynamic.size
  let newLen := (r.rows.length+2)*stride
  (h.v.sections[h.v.names]?).all (fun s => s.kind == 3) &&
  !r.rows.any (fun row => row.1 == 15 || row.1 == 29) &&
    h.dyn.file.len == (r.rows.length+1)*stride &&
    newLen ≤ h.runtime.len &&
    h.v.segments.zipIdx.all (fun (p,i) => p.kind != 2 || newLen ≤ h.program i .memorySize) &&
    (h.row src (r.rows.length+1)).1 == 0 &&
    h.v.sections.all (fun s => s == h.dyn || s.kind == 8 ||
      s.file.pos+s.file.len ≤ h.dyn.file.pos || h.dyn.file.pos+newLen ≤ s.file.pos)

structure CapacityPlan (src : ByteArray) where
  original : Read
  trace : List Span
  source : read src = .ok (original,trace)
  index : Nat
  selected : uniqueIndex original.head.v.sections (· == original.head.dyn) "linked DYNAMIC owner" = .ok index
  owner : (original.head.v.sections[index]? == some original.head.dyn) = true
  gates : capacityGates src original = true
  field : SectionFieldPlan original.head.v src index .fileSize
    ((original.rows.length+2)*original.head.v.format.dynamic.size)

def CapacityPlan.output (p : CapacityPlan src) := p.field.output

def capacityPlan (src : ByteArray) : Except String (CapacityPlan src) := do
  match source : read src with
  | .error e => throw e
  | .ok (r,ss) =>
    match selected : uniqueIndex r.head.v.sections (· == r.head.dyn) "linked DYNAMIC owner" with
    | .error e => throw e
    | .ok i =>
     if owner : (r.head.v.sections[i]? == some r.head.dyn) = true then
      if gates : capacityGates src r = true then
        let field ← r.head.v.planSectionField src i .fileSize
          ((r.rows.length+2)*r.head.v.format.dynamic.size)
        return ⟨r,ss,source,i,selected,owner,gates,field⟩
      else throw "linked DYNAMIC has no extendible runtime record"
     else throw "missing linked DYNAMIC owner"

def capacitySource (src : ByteArray) : Except String ByteArray := do
  return (← capacityPlan src).output
end Patchelf.Elf.ClassView.StoredRunpath
