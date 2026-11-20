import Patchelf.Elf.ClassInterpRepair
import Qualify
namespace Patchelf.Elf.ClassView.InterpUseful
structure Exact (src path : ByteArray) (v : View) (s names : Section) (p : Segment)
    (si pi : Nat) : Prop extends Source src path v s names p where
  sectionIndex : v.sections.zipIdx.filter (fun (q, _) =>
    (StringTable.mk (names.file.bytes src)).lookup q.name == some ".interp".toUTF8) = #[(s,si)]
  segmentIndex : v.segments.zipIdx.filter (fun (q, _) => q.kind == 3) = #[(p,pi)]
  active : (s.file.pos < p.file.pos || p.file.pos+p.file.len < s.file.pos+s.file.len ||
    s.kind != 1 || path.isEmpty || path.size ≥ s.file.len) = false
  exactWidth : (p.file == s.file && path.size+1 == s.file.len) = true

theorem exact_useful (h : Exact src path v s names p si pi) :
    ∃ out, v.rebindInterpreter? src path = .ok (some out) ∧ view out = .ok v ∧
      (view out >>= (·.kernelInterpreter out)) = .ok (InterpSection.visible path) ∧
      (view out >>= (·.interpreter out)) = .ok (InterpSection.visible path) := by
  obtain ⟨out,real,viewed,kernel,sect⟩ := useful h.toSource
  refine ⟨out,?_,viewed,kernel,sect⟩
  delta View.rebindInterpreter?
  rw [h.nameTable]
  change (match v.sections.zipIdx.filter (fun (q,_) =>
      (StringTable.mk (names.file.bytes src)).lookup q.name == some ".interp".toUTF8) with
    | #[(t,i)] => _ | _ => _) = _
  rw [h.sectionIndex,h.segmentIndex]
  change (if (s.file.pos < p.file.pos || p.file.pos+p.file.len < s.file.pos+s.file.len ||
    s.kind != 1 || path.isEmpty || path.size ≥ s.file.len) = true then _ else _) = _
  rw [h.active]
  change (if (p.file == s.file && path.size+1 == s.file.len) = true then _ else _) = _
  rw [h.exactWidth]
  change (match v.setInterpreter src path with | .ok y => _ | _ => _) = _
  rw [real]
  rfl

deriving instance DecidableEq for Section

structure ExactInput (src path : ByteArray) extends Qualified src path where
  si : Nat
  pi : Nat
  exactSource : Exact src path v s names p si pi

def checkExact (src path : ByteArray) : Except String (ExactInput src path) := do
  let q ← check src path
  let table : StringTable := ⟨q.names.file.bytes src⟩
  let sections := q.v.sections.zipIdx.filter (fun (s,_) => table.lookup s.name == some ".interp".toUTF8)
  let programs := q.v.segments.zipIdx.filter (fun (p,_) => p.kind == 3)
  let ⟨(_,si),_⟩ ← selected sections[0]? "section index"
  let ⟨(_,pi),_⟩ ← selected programs[0]? "program index"
  let ⟨hs⟩ ← fact (sections = #[(q.s,si)]) "section roles"
  let ⟨hp⟩ ← fact (programs = #[(q.p,pi)]) "program roles"
  let ⟨active⟩ ← fact ((q.s.file.pos < q.p.file.pos || q.p.file.pos+q.p.file.len < q.s.file.pos+q.s.file.len ||
    q.s.kind != 1 || path.isEmpty || path.size ≥ q.s.file.len) = false) "selected interval"
  let ⟨width⟩ ← fact ((q.p.file == q.s.file && path.size+1 == q.s.file.len) = true) "exact width"
  return ⟨q,si,pi,⟨q.source,hs,hp,active,width⟩⟩
#print axioms exact_useful
end Patchelf.Elf.ClassView.InterpUseful
