import Caller
import Index
open Patchelf Elf CLI ClassView MappedPathSet
namespace AddPublication

/-- The live chooser after original single-pool preparation fails. Its input is the
    index-only proposal, whose later cleanup and re-election can change more bytes. -/
def finishStored (src : ByteArray) (s : PathNameSource) (raw candidate : ByteArray) :=
  (do
    let b ← ((finishChecked src s raw false candidate).orElseLazy fun _ =>
      shortened src s raw false >>= fun out => finishChecked src s raw false out).toOption
    guard (validateBytes b.val).isOk
    return b.val)

theorem storedSelection (src raw candidate : ByteArray) (e : ElfFile) (s : PathNameSource)
    (text : (!raw.isEmpty && !raw.data.contains 0)=true)
    (acquired : pathNameSource src=.ok (some s))
    (changed : (acceptElected src s s raw false src).isOk=false)
    (whole : ((FileTrailer.split src e).body == src)=true)
    (cache : ((ResolutionCache.cacheOwner src e).toOption == some none &&
      (s.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)=true)
    (single : PathOccurrences.multiple s=false)
    (why : CliError) (separate : requirePathPool src e=.error why)
    (index : stored src s 29 raw=.ok candidate) :
    storedMode? src raw e false = finishStored src s raw candidate := by
  have refused : replaceMultiplePathsBytes {forceRpath := false} src e raw = .error why := by
    simp [replaceMultiplePathsBytes,separate,bind,Except.bind]
  simp only [storedMode?,text,acquired,whole,refused,finishStored]
  let test := fun (x : Checked src s raw false) => do
    guard (validateBytes x.val).isOk
    pure (f := Option) x.val
  change (if (acceptElected src s s raw false src).isOk then some src else
    (do
      guard ((ResolutionCache.cacheOwner src e).toOption == some none &&
        (s.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)
      guard (!PathOccurrences.multiple s)
      (chooseChanged src s raw false (.error (reprStr why))).toOption >>= test)) = _
  simp only [changed,cache,single,Bool.not_false,Bool.false_eq_true,if_false]
  change (((stored src s 29 raw >>= fun b => finishChecked src s raw false b).orElseLazy
    fun _ => shortened src s raw false >>= fun b => finishChecked src s raw false b).toOption >>= test) = _
  rw [index]
  rfl

/-- The selected branch restores the original holes/trailer. The final ordinary
    setter is still reachable if cleanup, shortening or validation fails. -/
def alternate (src raw : ByteArray) (s : PathNameSource) (pe : ParsedElf)
    (dest file : String) (selected : Option ByteArray) : IO ByteArray := do
  let a := setArgs raw dest file
  let opts : Options := {outputPath := some dest}
  if let some out := selected then
    return ← restorePathOutput a opts src pe.elf (FileTrailer.split src pe.elf) out
  let out ← ordinaryPathBody a opts src true pe
  IO.ofExcept (PathOccurrences.checkOrRepair src s raw false out)

private theorem ioBind (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

attribute [local irreducible] restorePathOutput ordinaryPathBody storedMode? PathOccurrences.checkOrRepair

theorem preferredSelection (src raw : ByteArray) (pe : ParsedElf) (s : PathNameSource) (dest file : String)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ())
    (kind : pe.elf.header.objType=3) (acquired : pathNameSource src=.ok (some s)) :
    preferredPathOutput (setArgs raw dest file) {outputPath:=some dest} src =
      alternate src raw s pe dest file (storedMode? src raw pe.elf false) := by
  have initial : ordinaryPathInput (setArgs raw dest file) src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioBind]
  unfold preferredPathOutput alternate
  rw [initial]
  simp only [ioBind]
  change (do
    if let some out := storedMode? src raw pe.elf false then
      return ← restorePathOutput (setArgs raw dest file) _ src pe.elf (FileTrailer.split src pe.elf) out
    let out ← ordinaryPathBody (setArgs raw dest file) _ src true pe
    match ← IO.ofExcept (pathNameSource src) with
    | some t => IO.ofExcept (PathOccurrences.checkOrRepair src t raw false out)
    | none => pure out) = _
  rw [acquired]
  rfl
end AddPublication
