import TypedRows
import NumericTape
import RowTransport
import PlacedIndex
open Patchelf.Elf Patchelf.CLI Patchelf.Elf.Encoder Patchelf.Research.TablePlacement
namespace FixedOrigin.GrowingNames.Transport
open Wire
private def check (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def scalar (e back : ElfFile) (len fresh : Nat) (d : DynEntry) :=
  placedAddress e back (syncDtStrszEntry len.toUInt64 (retagValue fresh.toUInt64 d))

/-- The only placement-specific stability check on ordinary address cells is made on their
original tag and address. The two updated non-address tags have no address owner to rebase. -/
def sourceCell (e back : ElfFile) (base len fresh : Nat) (d : DynEntry)
    (lenFit : len < 2^64) (offFit : fresh < 2^64) :
    Except String (PLift (pair (scalar e back len fresh d) = edit base len fresh (pair d))) := do
  let u := d.tag.encodeU64.toNat
  if run : d.tag = .runpath then
    have code : u = 29 := by simp only [u,run]; rfl
    have stable : scalar e back len fresh d = ⟨.runpath,fresh.toUInt64⟩ := by
      obtain ⟨t,val⟩ := d; change t = _ at run; subst t; rfl
    return ⟨by rw [stable]; simp [edit,pair,←show u=d.tag.encodeU64.toNat from rfl,code,Nat.mod_eq_of_lt offFit];rfl⟩
  else if sz : d.tag = .strsz then
    have code : u = 10 := by simp only [u,sz]; rfl
    have stable : scalar e back len fresh d = ⟨.strsz,len.toUInt64⟩ := by
      obtain ⟨t,val⟩ := d; change t = _ at sz; subst t; rfl
    return ⟨by rw [stable]; simp [edit,pair,←show u=d.tag.encodeU64.toNat from rfl,code,Nat.mod_eq_of_lt lenFit];rfl⟩
  else
    let ⟨ordinary⟩ ← check (u ≠ 29 ∧ u ≠ 10) "ambiguous original tag encoding"
    let a := placedAddress e back d
    let ⟨coord⟩ ← check (a.tag = d.tag ∧ a.value.toNat = (if u = 5 then base else d.value.toNat))
      "original address has a different placement"
    have reduced : scalar e back len fresh d = a := by simp [scalar,retagValue,syncDtStrszEntry,run,sz,a]
    return ⟨by simp only [reduced,pair,edit,coord.1,coord.2,←show u=d.tag.encodeU64.toNat from rfl,
      if_neg ordinary.1,if_neg ordinary.2]⟩
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.sourceCell
