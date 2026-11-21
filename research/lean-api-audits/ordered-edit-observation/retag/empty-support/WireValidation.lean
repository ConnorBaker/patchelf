import FiniteTyped

namespace Patchelf.Research.ProductionInsertion
open Elf

/-- Shared loader checks, excluding the section representation's extent policy. -/
def LoaderGeometry (e : ElfFile) : Prop :=
  e.ptInterpAgreement ∧ e.ptDynamicAgreement ∧ e.segmentCongruence ∧ e.sectionFileInSomePtLoad

/-- Each positive file-backed declaration denotes bytes present in this image.
    Empty, NOBITS and NULL anchors provide no writable-coordinate evidence. -/
def DeclaredBacking (size : Nat) (rows : Array SectionHeader) : Prop :=
  ∀ (i : Nat) (hi : i < rows.size),
    let s := rows[i]'hi
    s.type ≠ Layout.ShType.SHT_NULL → s.type ≠ Layout.ShType.SHT_NOBITS →
      s.size.val ≠ 0 → s.offset.val + s.size.val ≤ size

/-- Closed file-header observations, independently of typed encoded payload lengths. -/
def DeclaredSupport (bs : ByteArray) (e : ElfFile) : Prop :=
  let rows := Decode.decodeShdrs bs e.header.shoff.val e.header.shnum.toNat
  DeclaredBacking bs.size rows ∧ declaredSectionsDisjoint rows ∧ declaredTableDisjoint e.header rows

/-- The byte validator's domain; this is not the historical typed IsLoadableBytes. -/
def IsWireLoadableBytes (bs : ByteArray) : Prop :=
  match parse bs with
  | .error _ => False
  | .ok pe => LoaderGeometry pe.elf ∧ DeclaredSupport bs pe.elf

private theorem backing_iff (size : Nat) (rows : Array SectionHeader) :
    (rows.any (fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
      s.size.val != 0 && size < s.offset.val + s.size.val)) = false ↔ DeclaredBacking size rows := by
  simp [DeclaredBacking]

private theorem core_iff (e : ElfFile) (p q : Bool) :
    validateElfFileWithSupport e (p,q) = .ok () ↔
      e.IsValid ∧ p = true ∧ q = true ∧ LoaderGeometry e := by
  have cover := coverage_lookup e
  unfold validateElfFileWithSupport LoaderGeometry
  simp only [Bool.false_eq_true, if_false]
  by_cases v : e.IsValid <;> by_cases i : e.ptInterpAgreement <;>
    by_cases d : e.ptDynamicAgreement <;> by_cases c : e.segmentCongruence <;>
    cases p <;> cases q <;> simp [v,i,d,c,cover.symm]
  cases h : firstOutOfLoadSection e <;> simp

theorem validateImageSections_iff (bs : ByteArray) (e : ElfFile) :
    validateImageSections bs e = .ok () ↔ e.IsValid ∧ LoaderGeometry e ∧ DeclaredSupport bs e := by
  let rows := Decode.decodeShdrs bs e.header.shoff.val e.header.shnum.toNat
  change (if rows.any _ then _ else _) = (Except.ok () : Except ValidateFailure Unit) ↔
    e.IsValid ∧ LoaderGeometry e ∧
      (DeclaredBacking bs.size rows ∧ declaredSectionsDisjoint rows ∧ declaredTableDisjoint e.header rows)
  by_cases back : DeclaredBacking bs.size rows
  · have absent := (backing_iff bs.size rows).mpr back
    rw [absent]
    simp [core_iff, back, and_assoc, and_left_comm, and_comm]
    rfl
  · have present : (rows.any (fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
        s.size.val != 0 && bs.size < s.offset.val + s.size.val)) = true := by
      cases h : rows.any (fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
        s.size.val != 0 && bs.size < s.offset.val + s.size.val)
      · exact False.elim (back ((backing_iff bs.size rows).mp h))
      · rfl
    rw [present]
    simp [back]

theorem validateBytes_iff_wire (bs : ByteArray) :
    validateBytes bs = .ok () ↔ IsWireLoadableBytes bs := by
  unfold validateBytes IsWireLoadableBytes
  cases h : parse bs with
  | error e => simp
  | ok pe => simp [validateImageSections_iff, pe.isValid]

#print axioms validateImageSections_iff
#print axioms validateBytes_iff_wire
end Patchelf.Research.ProductionInsertion
