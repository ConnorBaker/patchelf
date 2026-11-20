import CollectRoles
import RoleEffectFrom
import ScheduleRead
open Patchelf.Elf ClassView MappedPathSet
namespace FixedOrigin.GrowingNames.Transport

abbrev Pools (t : PathNameSource) (bs : ByteArray) := (∀ r ∈ t.linked, r.pool = bs) ∧
    ∀ w ∈ t.worlds, ∀ r ∈ w.2, r.pool = bs

def sourceEffects {h : GrowRows.Source src e text} (g : NamesOf h) (before : Array (Nat × Nat))
    (base len : Nat) (s t : PathNameSource) (sa : References s) (ta : References t)
    (symbols : Symbols s t) (pools : Pools t (Version.editedPool h).bytes)
    (table : RoleSchedule t (before.map (edit base len h.v.dynstr.size))) :
    Except String (PLift (normalize t.meaning = setMeaning s.meaning text false ∧ policies t = policies s)) := do
  if plain : text.isEmpty = false then
    let ⟨links⟩ ← collect (P := RolePair text) s.linked.toList t.linked.toList fun i hx hy => do
      have mem : t.linked.toList[i] ∈ t.linked := by simp
      let ⟨rows⟩ ← roleEffectFrom g _ _ base len before (pools.1 _ mem) (table.linked _ mem)
      return ⟨rows (sa.1 i hx) (ta.1 i hy), symbols.2.1.2 i hx hy⟩
    let ⟨worlds⟩ ← collect (P := WorldPair text) s.worlds t.worlds fun i hx hy => do
      if page : t.worlds[i].1 = s.worlds[i].1 then
        let ⟨rs⟩ ← collect (P := RolePair text) s.worlds[i].2 t.worlds[i].2 fun j ax ay => do
          let cw := List.getElem_mem hy
          let cr := List.getElem_mem ay
          let ⟨rows⟩ ← roleEffectFrom g _ _ base len before (pools.2 _ cw _ cr) (table.mapped _ cw _ cr)
          return ⟨rows (sa.2 i hx j ax) (ta.2 i hy j ay), (symbols.2.2.2 i hx hy).2 j ax ay⟩
        return ⟨page,rs⟩
      else throw "runtime page changed"
    return ⟨fold_roles plain symbols.1 links worlds⟩
  else throw "empty growing path"
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.sourceEffects
