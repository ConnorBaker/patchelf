import QualifyVerdefSlot
import RangeReads
namespace Patchelf.Research.VerdefPath
open Elf Elf.ClassView

def proveReads? (a : Input) (src text : ByteArray) : Option (PLift (ReadResources a src text)) := do
  let ⟨hfile⟩ ← certify? (a.pool.file.pos+a.pool.file.len ≤ src.size)
  let ⟨hsafe⟩ ← certify? (StringTable.NoNullBytes text)
  let ⟨hrefs⟩ ← certify? (refStrings (a.strings src) a.active = .ok a.refs)
  let ⟨hoffsets⟩ ← certify? (∀ row ∈ a.active, stringTag row.1 = true →
    if row.1 = a.oldTag src then row.2 = a.start src else a.hits src row.2 = false)
  return ⟨⟨hfile,hsafe,hrefs,hoffsets⟩⟩

theorem proveReads?_complete (a : Input) (src text : ByteArray) (r : ReadResources a src text) :
    (proveReads? a src text).isSome = true := by
  simp only [proveReads?,certify?,dif_pos r.file,dif_pos r.safe,dif_pos r.refs,dif_pos r.offsets]
  rfl

/-- Shared Input for source-only operation gates and actual retained-reader resources. -/
def qualifyReads? (src text : ByteArray) (force : Bool) :
    Except String (Σ a : Input, PLift (Gates a src text force ∧ ReadResources a src text)) := do
  let ⟨a,⟨g⟩⟩ ← qualify? src text force
  let some ⟨r⟩ := proveReads? a src text | throw "source/request outside retained-reader resources"
  return ⟨a,⟨g,r⟩⟩

abbrev SourcePacket (a : Input) (src text : ByteArray) (force : Bool) : Prop :=
  Gates a src text force ∧ ReadResources a src text ∧
    a.refs.any (fun (key,_) => key == 15 || key == 29) = true

def proveSourcePacket? (a : Input) (src text : ByteArray) (force : Bool) :
    Option (PLift (SourcePacket a src text force)) := do
  let ⟨g⟩ ← proveGates? a src text force
  let ⟨r⟩ ← proveReads? a src text
  let ⟨hasPath⟩ ← certify? (a.refs.any (fun (key,_) => key == 15 || key == 29) = true)
  return ⟨g,r,hasPath⟩

theorem proveSourcePacket?_complete (a : Input) (src text : ByteArray) (force : Bool)
    (h : SourcePacket a src text force) : (proveSourcePacket? a src text force).isSome = true := by
  have hg := proveGates?_complete a src text force h.1
  have hr := proveReads?_complete a src text h.2.1
  cases eg : proveGates? a src text force with
  | none => simp only [eg,Option.isSome_none,Bool.false_eq_true] at hg
  | some gp =>
    cases er : proveReads? a src text with
    | none => simp only [er,Option.isSome_none,Bool.false_eq_true] at hr
    | some rp =>
      simp only [proveSourcePacket?,eg,er,certify?,dif_pos h.2.2]
      rfl

def sourcePacket? (src text : ByteArray) (force : Bool) :
    Except String (Σ a : Input, PLift (SourcePacket a src text force)) := do
  let a ← sourceInput src
  let some proof := proveSourcePacket? a src text force | throw "source/request outside qualified GNU path profile"
  return ⟨a,proof⟩

theorem alias_excludes_gates (a : Input) (src text : ByteArray) (force : Bool)
    (alias : a.defs.names.any (fun (off,_) => a.hits src off) = true) :
    ¬Gates a src text force := by
  intro g
  have names := g.names
  simp only [alias,Bool.not_true,Bool.false_eq_true] at names
end Patchelf.Research.VerdefPath
