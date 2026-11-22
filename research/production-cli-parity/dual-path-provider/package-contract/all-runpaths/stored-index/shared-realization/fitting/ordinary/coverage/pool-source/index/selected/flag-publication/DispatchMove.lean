import OrdinaryPublication

open Patchelf Elf ClassView CLI PackageRpath.Publication
namespace Moved.Publication

private theorem triedAt (x : IO ByteArray) (k : Option ByteArray → IO Unit) (w v : Void IO.RealWorld)
    (bad : x w = .error err v) :
    ((try pure (some (← x)) catch _ => pure none : IO (Option ByteArray)) >>= k) w = k none v := by
  change EST.bind (EST.tryCatch (EST.bind x _) _) k w = _
  simp only [EST.bind,EST.tryCatch,bad]
  rfl

private theorem handledAt (x : IO ByteArray) (k : Except IO.Error ByteArray → IO Unit) (w v : Void IO.RealWorld)
    (bad : x w = .error err v) :
    ((liftM x.toBaseIO : IO (Except IO.Error ByteArray)) >>= k) w = k (.error err) v := by
  change EST.bind (BaseIO.toEIO (EIO.toBaseIO x)) k w = _
  simp only [EST.bind,BaseIO.toEIO,EIO.toBaseIO,bad]

def classChoice (src raw : ByteArray) := do
  let e ← PathOccurrences.evidence src raw true
  e.place src raw true none fun page => setClassPath src raw true none (page.getD 4096) false

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
attribute [local irreducible] preferredPathOutput ordinaryPathBody ordinaryPathInput
  publishPathOrNeeded moveOrdinaryPool PathOccurrences.evidence PathOccurrences.Evidence.place
  parse validateBytes setClassPath classChoice

/-- Observable outcomes of the three earlier attempts; IO failures may advance the world. -/
structure Misses (src raw : ByteArray) (dest file : String) (cfg : Options) (pe : ParsedElf)
    (start middle finish : Void IO.RealWorld) where
  preferredError : IO.Error
  classError : String
  typedError : IO.Error
  preferred : preferredPathOutput (forceArgs raw dest #[file]) cfg src start=.error preferredError middle
  classed : classChoice src raw=.error classError
  typed : ordinaryPathBody (forceArgs raw dest #[file]) cfg src false pe middle=.error typedError finish

theorem dispatch (src raw out : ByteArray) (dest file : String) (cfg : Options) (pe : ParsedElf)
    (w w' wp wt : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src w')
    (cls : src[4]?=some 2) (little : src[5]?=some 1)
    (force : cfg.forceRpath=true) (page : cfg.pageSize=none)
    (plain : raw.data.contains 0=false) (nonempty : raw.isEmpty=false)
    (early : Misses src raw dest file cfg pe w' wp wt)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (moved : moveOrdinaryPool src pe.elf raw=.ok out) :
    flagFile (forceArgs raw dest #[file]) cfg ⟨file⟩ w =
      (publishPathOrNeeded (forceArgs raw dest #[file]) cfg ⟨file⟩ src out : IO Unit) wt := by
  let a := forceArgs raw dest #[file]
  have original : ordinaryPathInput (forceArgs raw dest #[file]) src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have noClass : ∀ m, classFlags a m=false := by intro m;cases m <;> rfl
  have noMips : linuxMips32 src = false := by simp [linuxMips32,cls]
  simp only [a,forceArgs] at noClass
  have first := fun k => triedAt _ k _ _ early.preferred
  have second := fun k => handledAt _ k _ _ early.typed
  simp only [forceArgs] at first second original
  have zero : (0 : UInt8) ∉ raw.data := by simpa using plain
  have h := early.classed
  unfold classChoice at h
  change flagFile a cfg ⟨file⟩ w = _
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  simp only [EST.bind,read]
  simp [ordinaryI386Set,cls,little,noMips,noClass,first,original,second,moved,h,nonempty,zero,force,page,
    forceArgs,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,
    FlagArgs.bytesValue,List.lookup,ioLeft,ioRight,a]
end Moved.Publication
