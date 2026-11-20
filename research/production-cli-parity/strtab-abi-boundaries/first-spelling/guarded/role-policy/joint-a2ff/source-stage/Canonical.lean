import Singleton
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FirstStage

theorem first_action (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (mode : Bool) (path : ByteArray)
    (xs : List DynEntry) (tags : ∀ d ∈ xs, passive d.tag) (z : UInt64)
    (original : e.dynamic = some (xs.toArray.push ⟨.null,z⟩)) (present : v.dynamic.isSome)
    (absent : ((xs.toArray.push ⟨.null,z⟩).filter DynEntry.isRpathish) = #[])
    (initial : v.dynamic = some (DynamicSection.empty v.dynstr))
    (pool : v.dynstr.size = 0 ∨ v.dynstr.toTable = nulPool)
    (nonempty : path.size ≠ 0) (raw : StringTable.NoNullBytes path) :
    let edited := replacePathBytes src e v mode path present none
    edited.dynstr.toTable.lookup 1 = some path ∧
    ∃ d, edited.dynamic = some d ∧ patchDynamicEntries (xs.toArray.push ⟨.null,z⟩) d =
      (xs.toArray.push ⟨if mode then .rpath else .runpath,1⟩).push ⟨.null,z⟩ := by
  rcases pool with zero | one
  · exact ⟨firstPathReads _ _ _ _ _ _ _ zero raw,typed_action _ _ _ _ _ _ tags _ initial _ zero⟩
  · obtain ⟨grow,width,action⟩ := singleton_action src e v mode path _ original absent present one nonempty
    dsimp only
    rw [action]
    let pool := nulPool.appendPathBytes path
    let off : Fin pool.size := ⟨1,width⟩
    have empty_cast (a b : StringSection) (h : a.size ≤ b.size) :
        (DynamicSection.empty a).rebase (ds' := b) h = DynamicSection.empty b := by
      simp [DynamicSection.rebase,DynamicSection.empty]
    constructor
    · change (StringTable.mk ((nulPool.bytes ++ path).push 0)).lookup 1 = _
      have push (a b : ByteArray) (c : UInt8) : (a ++ b).push c = a ++ b.push c := by
        apply ByteArray.ext
        rw [ByteArray.data_push,ByteArray.data_append,ByteArray.data_append,ByteArray.data_push]
        simp only [Array.push_eq_append,Array.append_assoc]
      rw [push]
      exact Patchelf.Research.ProductionInsertion.raw_appended_path nulPool.bytes path raw
    · refine ⟨(DynamicSection.empty pool).setRpathTag mode off,?_,first_rows pool xs tags z mode off⟩
      simp [setPathInPool,initial,empty_cast,pool,off]
end FirstStage
#print axioms FirstStage.first_action
