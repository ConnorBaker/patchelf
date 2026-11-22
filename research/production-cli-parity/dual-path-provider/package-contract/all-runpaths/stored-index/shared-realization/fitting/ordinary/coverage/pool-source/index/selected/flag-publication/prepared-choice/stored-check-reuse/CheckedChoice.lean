module
public import PublicationProjection
public import SharedCheck
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView MappedPathSet
namespace StoredCompact

theorem checked_exit {op : Except String ByteArray}
    (plain : text.data.contains 0 = false) :
    (do let out ← (chooseSet src (some s) text force op).toOption
        guard ((validateBytes out).isOk)
        (PathOccurrences.check src s text force out).toOption) =
    (do let out ← (chooseSet src (some s) text force op).toOption
        guard ((validateBytes out).isOk)
        if PathOccurrences.multiple s then (PathOccurrences.check src s text force out).toOption else some out) := by
  cases chosen : chooseSet src (some s) text force op with
  | error e => rfl
  | ok result =>
    cases single : PathOccurrences.multiple s with
    | true => rfl
    | false =>
      simp only [Except.toOption, bind, Option.bind]
      rw [PackageRpath.Publication.occurrence_of_check plain single (chooseSet_checked chosen)]
      rfl
end StoredCompact
