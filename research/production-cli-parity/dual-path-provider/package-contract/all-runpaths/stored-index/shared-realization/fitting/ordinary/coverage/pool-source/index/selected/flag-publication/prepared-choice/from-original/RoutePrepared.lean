import ObserveStages
open Patchelf Elf ClassView CLI PackageRpath.Publication
namespace Moved.Publication

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
attribute [local irreducible] preferredPathOutput ordinaryPathBody ordinaryPathInput
  preparePathOrNeeded preparePathFile movedPublication? PathOccurrences.evidence PathOccurrences.Evidence.place
  parse validateBytes setClassPath classChoice movablePath?

theorem oncePrepared (src raw : ByteArray) (dest file : String) (cfg : Options) (pe : ParsedElf)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w')
    (cls : src[4]?=some 2) (little : src[5]?=some 1) (force : cfg.forceRpath=true) (page : cfg.pageSize=none)
    (movable : movablePath? (forceArgs raw dest #[file]) cfg src = some raw)
    (classed : classChoice src raw = .error classWhy)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (moved : movedPublication? (forceArgs raw dest #[file]) cfg ⟨file⟩ src pe.elf raw = some (.ok commit)) :
    flagFile (forceArgs raw dest #[file]) cfg ⟨file⟩ w =
      earlierActions (forceArgs raw dest #[file]) cfg ⟨file⟩ src pe commit w' := by
  let a := forceArgs raw dest #[file]
  have original : ordinaryPathInput a src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have noClass : ∀ m, classFlags a m=false := by intro m;cases m <;> rfl
  have noMips : linuxMips32 src = false := by simp [linuxMips32,cls]
  have first := trying (preferredPathOutput a cfg src) w'
  unfold classChoice at classed
  simp only [a,forceArgs] at original noClass first moved movable
  change flagFile a cfg ⟨file⟩ w = _
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  simp only [EST.bind,read]
  simp [ordinaryI386Set,cls,little,noMips,noClass,first,original,moved,classed,force,page,
    forceArgs,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,
    FlagArgs.bytesValue,List.lookup,ioLeft,ioRight,a,movable,earlierActions,ordinaryAfter]
  first
  | rfl
  | cases pick : (outcome (preferredPathOutput (forceArgs raw dest #[file]) cfg src w')).1.toOption with
    | none => rfl
    | some x =>
      cases ready : preparePathOrNeeded (forceArgs raw dest #[file]) cfg ⟨file⟩ src x <;> rfl
end Moved.Publication
