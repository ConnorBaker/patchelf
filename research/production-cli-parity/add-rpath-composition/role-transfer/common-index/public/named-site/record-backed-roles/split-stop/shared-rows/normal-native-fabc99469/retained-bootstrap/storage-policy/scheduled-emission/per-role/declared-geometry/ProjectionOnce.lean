import TypedFields
open Patchelf Elf StoredNeeded EarlierRoot
namespace PrefixAdd

/-- Evaluate the public declared and typed geometry once on the original schedule's projections. -/
def Model.projectedWire (m : Model (src:=src) q) (valid : m.elf.IsValid) : Except ValidateFailure Unit := do
  if m.sh.any (fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
    s.size.val != 0 && src.size < s.offset.val+s.size.val) then throw .sectionBytesOutOfBounds
  validateLayoutWithSupport m.elf valid (decide (declaredSectionsDisjoint m.sh),decide (declaredTableDisjoint m.h m.sh)) false

theorem Model.wire_eq (m : Model (src:=src) q) (valid : m.elf.IsValid) :
    m.projectedWire valid = validateBytes (emit src q.ws) := by
  have head : parseImage (emit src q.ws)=.ok m.elf := m.image
  have parsed : parse (emit src q.ws)=.ok ⟨m.elf,valid⟩ := by simp [parse,head,valid,bind,Except.bind,pure,Except.pure]
  simp only [projectedWire,validateBytes,parsed,declaredSectionSupport,Model.elf,m.headers,emit_size,bind,Except.bind]
  split <;> rfl

def Model.once (m : Model (src:=src) q) (valid : m.elf.IsValid) :
    Except String (PLift (validateBytes (emit src q.ws)=.ok ())) :=
  match h : m.projectedWire valid with
  | .error e => .error e.message
  | .ok _ => .ok ⟨(m.wire_eq valid).symm.trans h⟩

end PrefixAdd
