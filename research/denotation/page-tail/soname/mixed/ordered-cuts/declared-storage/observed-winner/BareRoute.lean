import ClassEarlier
import CandidateInputs
open Patchelf Elf ClassView CLI PackageRpath.Publication
open Moved.Publication
namespace BareRunpath

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem isOkOk (x : α) : (Except.ok (ε := ε) x).isOk = true := rfl
private theorem optOk (x : α) : (Except.ok (ε := ε) x).toOption = some x := rfl
private theorem caught (x : α) (f : IO.Error → IO α) : tryCatch (pure x : IO α) f = pure x := rfl
attribute [local irreducible] preferredPathOutput ordinaryPathBody ordinaryPathInput
  pathOrNeededBytes pathBytes commitPrepared movedPublication? PathOccurrences.evidence PathOccurrences.Evidence.place
  foreignPathFlags Log.debug view View.runtimeCacheNotes parse validateBytes setClassPath classCandidate movablePath? storedPathValid

private theorem bareForeign (raw : ByteArray) (dest file : String) (x : ByteArray) :
    foreignPathFlags (args raw dest file) x = pure x := by
  simp [foreignPathFlags,replaceForeignNeeded,classDynamicFlags,args,FlagArgs.has,ioLeft]

/-- The unforced class arm can accept a stored path even when wire validation declines. -/
def offered (s raw : ByteArray) : Option ByteArray := do
  let x ← (classCandidate s raw none).toOption
  guard (((validateBytes x).isOk || storedPathValid s x raw) &&
    (x == s || (view s >>= (·.runtimeCacheNotes s)).toOption.any List.isEmpty))
  return x

theorem onceReady (src raw : ByteArray) (dest file : String) (cfg : Options) (pe : ParsedElf)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w')
    (cls : src[4]?=some 2) (little : src[5]?=some 1) (force : cfg.forceRpath=false) (page : cfg.pageSize=none)
    (movable : movablePath? (args raw dest file) cfg src = some raw)
    (classed : classCandidate src raw none = result)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (moved : movedPublication? (args raw dest file) cfg src pe.elf raw = some (.ok commit)) :
    flagFile (args raw dest file) cfg ⟨file⟩ w =
      chooseWith (args raw dest file) cfg src raw pe (commitPrepared (args raw dest file) cfg ⟨file⟩ src) (commitPrepared (args raw dest file) cfg ⟨file⟩ src commit) (offered src raw) w' := by
  let a := args raw dest file
  have original : ordinaryPathInput a src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have noClass : ∀ m, classFlags a m=false := by intro m;cases m <;> rfl
  have noMips : linuxMips32 src = false := by simp [linuxMips32,cls]
  have first := trying (β := Unit) (preferredPathOutput a cfg src) w'
  simp only [a,args] at original noClass first moved movable
  change flagFile a cfg ⟨file⟩ w = _
  delta chooseWith classWith offered ordinaryWith
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  dsimp only [FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.value,FlagArgs.ordinaryPathSet,List.lookup] at *
  simp only [EST.bind,read]
  have flags := bareForeign raw dest file
  simp only [args] at flags
  have rawClass := classed
  unfold classCandidate at rawClass
  simp [ordinaryI386Set,cls,little,noMips,noClass,first,original,moved,flags,rawClass,parsed,force,page,
    args,FlagArgs.ordinaryPathSet,FlagArgs.pathValue,
    List.lookup,ioLeft,ioRight,caught,a,movable,classed]
  cases result with
  | error => rfl
  | ok x =>
    by_cases h : ((validateBytes x).isOk = true ∨ storedPathValid src x raw = true) ∧ ((x == src) = true ∨
        (view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true)
    all_goals simp only [isOkOk,true_and,optOk,Option.bind_some,guard,h,if_true,if_false] <;> rfl
end BareRunpath
