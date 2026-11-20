import EagerVersionCells
import PlacedRelocationRange
namespace ElfDenotation.EagerPlaced
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles EagerVersym
/-- Described by source numeric program segments, independent of the bytes whose halfword will be read. -/
def atOffset (programs : List Program) (size addr : Nat) : Except String Nat := do
  if addr+2 ≤ 2^64 then
    let off ← mapped (segments programs) addr 2
    if off+2 ≤ size then return off else throw "VERSYM outside file"
  else throw "VERSYM address wraps"

theorem read_at (source : Buffer) (order : ByteOrder) (programs : List Program) (base : Nat)
    (r : Row .rela) (read : atOffset programs source.size (base+2*r.rawSymbol.toNat) = .ok off) :
    ∃ fit : off+2 ≤ source.size, readVersion source order programs base r = .ok
      (r.rawSymbol.toNat, (((⟨off⟩ : Span 2).field source fit).read (scalar order 2) source.bytes).val &&& 0x7fff) := by
  let addr := base+2*r.rawSymbol.toNat
  change atOffset programs source.size addr = .ok off at read
  unfold atOffset at read
  by_cases nowrap : addr+2 ≤ 2^64
  · cases mp : mapped (segments programs) addr 2 with
    | error e =>
      simp only [ite_eq_left nowrap,mp,Bind.bind,Except.bind] at read
      cases read
    | ok o =>
      by_cases bound : o+2 ≤ source.size
      · simp only [ite_eq_left nowrap,mp,Bind.bind,Except.bind,ite_eq_left bound,Pure.pure,Except.pure,Except.ok.injEq] at read
        subst off
        let e : Extent source programs := ⟨addr,o,2,nowrap,mp,bound⟩
        have actual : RuntimeRoles.mapExtent source programs (base+2*r.rawSymbol.toNat) 2 = .ok e :=
          RelocationNames.map_complete e
        refine ⟨bound,?_⟩
        simp [readVersion,actual,e,readNatural_field _ _ _ _ bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · simp only [ite_eq_left nowrap,mp,Bind.bind,Except.bind,ite_eq_right bound] at read
        cases read
  · simp only [ite_eq_right nowrap] at read
    cases read

theorem read_pair {s t : Buffer} {ps qs : List Program} {order : ByteOrder} {base : Nat} {r : Row .rela}
    (old : atOffset ps s.size (base+2*r.rawSymbol.toNat) = .ok off)
    (fresh : atOffset qs t.size (base+2*r.rawSymbol.toNat) = .ok off)
    (same : ∀ i : Fin 2, t.byte (off+i.val)=s.byte (off+i.val)) :
    ∃ val, readVersion s order ps base r=.ok val ∧ readVersion t order qs base r=.ok val := by
  obtain ⟨fs,hs⟩ := read_at s order ps base r old
  obtain ⟨ft,ht⟩ := read_at t order qs base r fresh
  have bytes : ((⟨off⟩ : Span 2).field t ft).getBytes t.bytes =
      ((⟨off⟩ : Span 2).field s fs).getBytes s.bytes := by
    funext i
    have hi := i.isLt
    simpa only [Span.field,Field.getBytes,Field.index,Buffer.byte,
      dite_eq_left (show off+i.val<t.size by omega),dite_eq_left (show off+i.val<s.size by omega)] using same i
  exact ⟨_,hs,by simpa only [Field.read,bytes] using ht⟩
end ElfDenotation.EagerPlaced
