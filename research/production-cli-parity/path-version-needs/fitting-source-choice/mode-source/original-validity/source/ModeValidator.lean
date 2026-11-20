import ModeImage
import OriginalFacts
import CanonicalSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace OriginalComparison.ModeImage

structure Checked (src : ByteArray) (ws : Words) (h : ElfHeader) where
  pe : ParsedElf
  result : parse (emit src ws) = .ok pe
  modelEq : pe.elf = model src ws h
  validation : validateElfFile pe.elf = .ok ()
  frames : Frames src ws h

/-- Assembly only; the caller derives both predicates from original resources. -/
def fromDerived (src : ByteArray) (ws : Words) (h : ElfHeader)
    (lic : Licensed src ws []) (head : Parse.parseHeader src = .ok h)
    (g : Frames src ws h) (complete : Resource src ws h)
    (valid : (model src ws h).IsValid)
    (validated : validateElfFile (model src ws h) = .ok ()) : Checked src ws h :=
  let m := model src ws h
  let pe : ParsedElf := ⟨m,valid⟩
  have result : parse (emit src ws) = .ok pe := by
    unfold parse
    rw [image lic g complete head]
    change (if v : m.IsValid then _ else _) = _
    rw [dif_pos valid]
    rfl
  ⟨pe,result,rfl,validated,g⟩

namespace SourceEquality
deriving instance DecidableEq for DynEntry
end SourceEquality

/-- This producer checks only original observations and the finite planned writes.
    The two emitted validity facts are obtained from the canonical update law. -/
def validateOriginal (src : ByteArray) (ws : Words) (h : ElfHeader)
    (lic : Licensed src ws []) (head : Parse.parseHeader src = .ok h)
    (old : StringSection) (pi lo hi width : Nat) (text : ByteArray) (force : Bool) :
    Except String (Checked src ws h) := do
  let e := original src h
  let facts ← ModeValidity.originalFacts e pi old text lo hi
  match idx : e.dynamicIdx with
  | none => throw "original DYNAMIC section is absent"
  | some di =>
    let ⟨bridge⟩ ← qualifyCanonical src ws h di pi lo width (hi-lo) text force
    let d := (rows src h)[di]'bridge.dynBound
    let dyn := Decode.decodeDynamic src d.offset.val (d.size.val/16)
    let ⟨inside⟩ ← ModeValidity.demand (di < e.sections.size) "original DYNAMIC section is out of bounds"
    let ⟨dynSource⟩ ← ModeValidity.demand (e.dynamic = some dyn) "original dynamic decoders disagree"
    let ⟨poolSource⟩ ← ModeValidity.demand ((field ((rows src h)[pi]'bridge.poolBound)).bytes src = old.bytes)
      "original pool decoders disagree"
    let ⟨geom⟩ ← ModeValidity.demand (Licensed src ws [⟨0,64⟩] ∧
      (∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]) ∧
      (∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k])) "original declaration frame conflicts"
    let ⟨cover⟩ ← ModeValidity.demand (∀ k : Fin (rows src h).size, (rows src h)[k].type ≠ Layout.ShType.SHT_NOBITS →
      if ws.any (fun w => (field (rows src h)[k]).overlaps w.1)
      then (field (rows src h)[k]).pos+(field (rows src h)[k]).len ≤ src.size
      else Licensed src ws [field (rows src h)[k]]) "original section frame conflicts"
    have complete : Resource src ws h := by
      intro sh mem
      obtain ⟨k,hk,eq⟩ := Array.getElem_of_mem mem
      exact eq ▸ cover ⟨k,hk⟩
    have canonicalEq : model src ws h =
        (e.updateSectionContent pi (.strtab ⟨rewritePathRange old.bytes lo hi text⟩)).updateSectionContent di
          (.dynamic (dyn.map (ModeValidity.retag force))) := by
      simpa only [poolSource,Nat.add_sub_of_le facts.ordered] using bridge.equality
    have good := facts.valid dyn dynSource idx inside force
    have valid : (model src ws h).IsValid := by rw [canonicalEq]; exact good.1
    have checked : validateElfFile (model src ws h) = Except.ok () := by rw [canonicalEq]; exact good.2
    return fromDerived src ws h lic head ⟨geom.1,geom.2.1,geom.2.2⟩ complete valid checked

end OriginalComparison.ModeImage
