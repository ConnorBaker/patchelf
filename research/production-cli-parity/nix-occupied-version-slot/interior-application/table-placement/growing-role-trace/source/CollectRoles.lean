import PairedRoles
import RoleEffect
import Certify
open Patchelf.Elf ClassView MappedPathSet
namespace FixedOrigin.GrowingNames.Transport

/-- Check each occurrence with its own reader resources, retaining duplicates. -/
def collect {P : α → β → Prop} (xs : List α) (ys : List β)
    (one : (i : Nat) → (hx : i < xs.length) → (hy : i < ys.length) →
      Except String (PLift (P xs[i] ys[i]))) : Except String (PLift (Along P xs ys)) := do
  if h : xs.length = ys.length then
    let get (i : Fin xs.length) := one i.val i.isLt (h ▸ i.isLt)
    let ⟨all⟩ ← VersionSupport.allFacts get (List.finRange xs.length)
    return ⟨h, fun i hx _ => all ⟨i,hx⟩ (by simp)⟩
  else throw "role count changed"

abbrev References (s : PathNameSource) :=
  (∀ i (h : i < s.linked.toList.length), ValidRefs s.linked.toList[i]) ∧
  (∀ i (hi : i < s.worlds.length) j (hj : j < s.worlds[i].2.length), ValidRefs s.worlds[i].2[j])

abbrev Symbols (s t : PathNameSource) :=
  t.symbols = s.symbols ∧
  Along (fun a b : PathNameRole => b.symbols = a.symbols) s.linked.toList t.linked.toList ∧
  Along (fun a b : Nat × List PathNameRole =>
    Along (fun x y : PathNameRole => y.symbols = x.symbols) a.2 b.2) s.worlds t.worlds

def originalEffects (text : ByteArray) (s t : PathNameSource) (sa : References s) (ta : References t)
    (symbols : Symbols s t) : Except String (PLift
      (normalize t.meaning = setMeaning s.meaning text false ∧ policies t = policies s)) := do
  if plain : text.isEmpty = false then
    let ⟨links⟩ ← collect (P := RolePair text) s.linked.toList t.linked.toList fun i hx hy => do
      let ⟨rows⟩ ← roleEffect text _ _
      return ⟨rows (sa.1 i hx) (ta.1 i hy), symbols.2.1.2 i hx hy⟩
    let ⟨worlds⟩ ← collect (P := WorldPair text) s.worlds t.worlds fun i hx hy => do
      if page : t.worlds[i].1 = s.worlds[i].1 then
        let ⟨rs⟩ ← collect (P := RolePair text) s.worlds[i].2 t.worlds[i].2 fun j ax ay => do
          let ⟨rows⟩ ← roleEffect text _ _
          return ⟨rows (sa.2 i hx j ax) (ta.2 i hy j ay), (symbols.2.2.2 i hx hy).2 j ax ay⟩
        return ⟨page, rs⟩
      else throw "runtime page changed"
    return ⟨fold_roles plain symbols.1 links worlds⟩
  else throw "empty growing path"
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.originalEffects
