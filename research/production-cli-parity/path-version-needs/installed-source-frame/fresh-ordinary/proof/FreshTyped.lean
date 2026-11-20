import Patchelf.CLI.Flags
import Patchelf.Elf.Ops.Rpath

open Patchelf.Elf Patchelf.CLI
namespace Patchelf.Research.FreshPath

theorem append_selected {v : ValidElfFile} {text : String} (nonempty : v.dynstr.size ≠ 0)
    (noReuse : exclusivePath? src template v definitions = none)
    (newName : v.dynstr.findOffsetOf text.toUTF8 = none) (dyn : v.dynamic.isSome) :
    replacePathBytes src template v force text.toUTF8 dyn definitions =
      modifyRPath v force .set text dyn := by
  simp only [replacePathBytes,nonempty,↓reduceDIte,noReuse,newName,Id.run,pure]
  let act (pool : StringSection) (h : v.dynstr.size < pool.size) :=
    setPathInPool v force pool (Nat.le_of_lt h) ⟨v.dynstr.size,h⟩
  have rhs (h : v.dynstr.size < (v.dynstr.append text).1.size) :
      modifyRPath v force .set text dyn = act (v.dynstr.append text).1 h := by
    simp only [modifyRPath,growDynstrDynamicOp,ValidElfFile.growDynstr,act,setPathInPool,
      Option.map_map,Function.comp_def]
    rfl
  have size : v.dynstr.size < (v.dynstr.append text).1.size := by rw [StringSection.append_size]; omega
  rw [rhs size]
  have eq : v.dynstr.toTable.appendPathBytes text.toUTF8 = (v.dynstr.append text).1 := by
    have ext (a b : StringSection) (h : a.bytes = b.bytes) : a = b := by cases a; cases b; congr
    apply ext
    apply ByteArray.ext
    rw [show (v.dynstr.append text).1.bytes = (v.dynstr.bytes ++ text.toUTF8) ++ ⟨#[0]⟩ from rfl,ByteArray.data_append]
    rfl
  have bound : v.dynstr.size < (v.dynstr.toTable.appendPathBytes text.toUTF8).size := by rw [eq]; exact size
  change act _ bound = act _ _
  congr 1

/-- The ordinary single-path caller reaches its existing typed writer solely
    from these source checks. No target projection appears in the branch test. -/
theorem single_fresh {e : ElfFile} {row : DynEntry}
    (pool : requirePathPool src e = .ok ())
    (nonzero : e.dynstr.any (·.bytes.isEmpty) = false)
    (sizeTag : (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0) = false)
    (paths : (e.dynamic.getD #[]).filter (·.isRpathish) = #[row])
    (different : ((e.dynstr.bind (·.lookup row.value.toNat)) == some path) = false)
    (noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false) :
    replacePathRowsBytes opts src e path =
      runDynOp (source := some src) opts "setRpath" e
        (fun v h => replacePathBytes src e v opts.forceRpath path h none) := by
  simp [replacePathRowsBytes,pool,nonzero,sizeTag,paths,different,noDefs,withVersionPath,
    bind,Except.bind,pure,Except.pure]
  split <;> symm <;> assumption
end Patchelf.Research.FreshPath
