import FirstBoundary
open Patchelf.Elf Patchelf.CLI
namespace FirstStage
theorem handlerOutput (opts : Options) (src : ByteArray) (e : ElfFile) (path : ByteArray)
    (first : (e.dynstr.any (·.bytes.isEmpty) || (e.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0)) = true)
    (absent : (e.dynamic.getD #[]).filter (·.isRpathish) = #[])
    (noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    {policy} (meaning : firstPathMeaning src none = .ok policy)
    {v : ValidElfFile} (decoded : Adapter.ofElfFile e = .ok v)
    (present : v.dynamic.isSome) (free : FreeGrowth src e)
    (bytes : ByteArray) (ok : replacePathRowsBytes opts src e path = .ok (.bytes bytes)) :
    bytes = encodeEditWith opts.pageSize e (Adapter.toElfFile e (replacePathBytes src e v opts.forceRpath path present none)) (some src) := by
  unfold replacePathRowsBytes at ok
  simp only [first,if_true,meaning,absent,withVersionPath,noDefs,Bool.false_eq_true,if_false] at ok
  simp [stage opts src e path none decoded present free, Except.mapError,Bind.bind,Except.bind,
    Functor.map,Except.map,Pure.pure,Except.pure] at ok
  split at ok <;> first | contradiction | (split at ok <;> first | contradiction | exact RunResult.bytes.inj (Except.ok.inj ok.symm))

end FirstStage
#print axioms FirstStage.handlerOutput
