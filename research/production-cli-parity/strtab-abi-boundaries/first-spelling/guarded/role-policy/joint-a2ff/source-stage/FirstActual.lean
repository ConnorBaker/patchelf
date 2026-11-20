import Decoded
import FirstStage
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace FirstStage

private theorem empty_rebase (a b : StringSection) (h : a.size ≤ b.size) :
    (DynamicSection.empty a).rebase (ds' := b) h = DynamicSection.empty b := by
  simp [DynamicSection.empty,DynamicSection.rebase]

set_option maxRecDepth 2048 in
theorem typed_action (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (mode : Bool) (path : ByteArray)
    (xs : List DynEntry) (tags : ∀ d ∈ xs, passive d.tag) (z : UInt64)
    (dyn : v.dynamic = some (DynamicSection.empty v.dynstr)) (present : v.dynamic.isSome)
    (empty : v.dynstr.size = 0) :
    let edited := replacePathBytes src e v mode path present none
    ∃ d, edited.dynamic = some d ∧ patchDynamicEntries (xs.toArray.push ⟨.null,z⟩) d =
      (xs.toArray.push ⟨if mode then .rpath else .runpath,1⟩).push ⟨.null,z⟩ := by
  let seed : StringTable := ⟨⟨#[0]⟩⟩
  let pool := seed.appendPathBytes path
  have len : pool.size = 1 + path.size + 1 := by
    simp [pool,seed,StringTable.appendPathBytes,ByteArray.size_push]
    rfl
  have rule : replacePathBytes src e v mode path present none =
      setPathInPool v mode pool (by omega) ⟨1,by omega⟩ := by
    unfold replacePathBytes
    simp only [dif_pos empty]
    rfl
  dsimp only
  rw [rule]
  dsimp only [setPathInPool]
  rw [dyn]
  let off : Fin pool.size := ⟨1,by omega⟩
  refine ⟨(DynamicSection.empty pool).setRpathTag mode off,?_,?_⟩
  · simp [empty_rebase,off]
  · exact first_rows pool xs tags z mode off

theorem original_stage (opts : Options) (src : ByteArray) (e : ElfFile) (path : ByteArray)
    (s : Symbol) (xs : List DynEntry) (z : UInt64)
    (dyn : e.dynamic = some (xs.toArray.push ⟨.null,z⟩))
    (tags : ∀ d ∈ xs, passive d.tag) (sym : e.dynsym = some #[s]) (zero : s.st_name = 0)
    (free : FreeGrowth src e) :
    ∃ out, runDynOp (source := some src) opts "setRpath" e
      (fun tv h => replacePathBytes src e tv opts.forceRpath path h none) = .ok (.bytes out) := by
  obtain ⟨v,parsed,_,state⟩ := original_decodes e s xs z dyn tags sym zero
  exact ⟨_,stage opts src e path none parsed (by simp [state]) free⟩
end FirstStage
#print axioms FirstStage.typed_action
#print axioms FirstStage.original_stage
