import TypedFields
import PrefixSupport
open Patchelf Elf ClassView StoredNeeded EarlierRoot
open PrefixSupport
namespace PrefixAdd

def Model.declared (m : Model (src:=src) q) (d s lo mid hi : Nat) :
    Except String (PLift (declaredSectionSupport (emit src q.ws) m.elf = .ok (true,true))) := do
  let source := Decode.decodeShdrs src m.h.shoff.val m.h.shnum.toNat
  let old := source.mapIdx fun i row => if i=d ∨ i=s then {row with size := ⟨0⟩} else row
  let ⟨len⟩ ← needProof (m.sh.size = old.size) "section roster changed"
  let ⟨shape⟩ ← needProof (∀ i (j : i < m.sh.size), extent m.sh[i] =
    replace d s lo mid hi i (extent (old[i]'(by omega)))) "outside the two declared placements"
  let ⟨cut⟩ ← needProof (lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ src.size) "unbacked split"
  let ⟨prior⟩ ← needProof (declaredSectionsDisjoint old ∧ declaredTableDisjoint m.h old)
    "surviving original section or directory overlap"
  let ⟨back⟩ ← needProof (∀ i (j : i < old.size), (extent old[i]).2 ≤ src.size)
    "original section beyond EOF"
  let ⟨clear⟩ ← needProof (∀ i (j : i < old.size), apart (lo,hi) (extent old[i]))
    "prefix has an original section"
  let ⟨dir⟩ ← needProof (apart (m.h.shoff.val,m.h.shoff.val+old.size*Layout.shdrSize) (lo,hi))
    "prefix intersects original directory"
  return ⟨by
    obtain ⟨sections,table,onFile⟩ := relocated len shape ⟨cut.1,cut.2.1⟩ cut.2.2 prior back clear dir
    simp only [declaredSectionSupport,Model.elf,m.headers,emit_size]
    have bounded : m.sh.any (fun s => s.type != Layout.ShType.SHT_NULL &&
        s.type != Layout.ShType.SHT_NOBITS && s.size.val != 0 && src.size < s.offset.val+s.size.val) = false := by
      simp only [Array.any_eq_false]
      intro i ii
      have bound := onFile i ii
      by_cases a : m.sh[i].type=Layout.ShType.SHT_NOBITS <;> by_cases b : m.sh[i].type=Layout.ShType.SHT_NULL <;>
        by_cases z : m.sh[i].size.val=0 <;> simp_all [extent,bne_iff_ne]
    simp [bounded,sections,table]⟩

end PrefixAdd
