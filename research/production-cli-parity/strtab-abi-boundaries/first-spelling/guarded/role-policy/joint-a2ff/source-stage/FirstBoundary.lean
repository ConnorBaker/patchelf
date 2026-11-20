import FirstStage
open Patchelf.Elf Patchelf.CLI
namespace FirstStage

theorem publication_iff (opts : Options) (src : ByteArray) (e : ElfFile) (path : ByteArray)
    (first : (e.dynstr.any (·.bytes.isEmpty) ||
       (e.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0)) = true)
    (absent : (e.dynamic.getD #[]).filter (·.isRpathish) = #[])
    (noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    {policy} (meaning : firstPathMeaning src none = .ok policy)
    {v : ValidElfFile} (decoded : Adapter.ofElfFile e = .ok v)
    (present : v.dynamic.isSome) (free : FreeGrowth src e) :
    let out := encodeEditWith opts.pageSize e (Adapter.toElfFile e
      (replacePathBytes src e v opts.forceRpath path present none)) (some src)
    replacePathRowsBytes opts src e path = .ok (.bytes out) ↔
      firstPathMeaning out (some (if opts.forceRpath then 15 else 29,path)) = .ok policy := by
  dsimp only
  unfold replacePathRowsBytes
  simp only [first,if_true,meaning,absent,withVersionPath,noDefs,Bool.false_eq_true,if_false]
  simp [stage opts src e path none decoded present free, Except.mapError, Bind.bind, Except.bind,
    Functor.map, Except.map, Pure.pure, Except.pure]
  generalize firstPathMeaning _ (some _) = observed
  cases observed <;> simp [eq_comm]
end FirstStage
#print axioms FirstStage.publication_iff
