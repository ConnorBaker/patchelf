import OrdinaryPublication

open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView
namespace PackageRpath.Publication

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioTry (x : α) (f : IO.Error → IO α) : tryCatch (pure x : IO α) f = pure x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

def forceOptions (dest : String) (debug : Bool) : Options :=
  {debug, outputPath := ((some dest).filter (· != "")).map System.FilePath.mk, forceRpath := true}

attribute [local irreducible] parse commandSectionNames storedMode? FileTrailer.split
  preferredPathOutput publishPathOrNeeded

/-- The source has no suffix separated by the typed reader and every unowned
    interval is zero. This branch preserves any changed selected candidate. -/
theorem restoreOfOriginal (a : FlagArgs) (opts : Options) (e : ElfFile) (src out : ByteArray)
    (body : (FileTrailer.split src e).body = src)
    (holes : ((FileTrailer.split src e).holes.filter (FileTrailer.hasData src)).isEmpty = true) :
    restorePathOutput a opts src e (FileTrailer.split src e) out = pure out := by
  by_cases same : out = src
  · simp [restorePathOutput,same]
  · have restored : FileTrailer.restore src e (FileTrailer.split src e) out = .ok out := by
      simp [FileTrailer.restore,body,holes,same,pure,Except.pure,bind,Except.bind]
    simp [restorePathOutput,same,restored,body,IO.ofExcept,ioLeft]

/-- After the real file read, bare FORCE/SET and its selected candidate enter
    the normal publisher with those very bytes. The destination and optional
    debug value are the actual option fields computed by runFlags. -/
theorem flagFileOfMode (src out text : ByteArray) (pe : ParsedElf) (dest file : String)
    (debug : Bool) (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w')
    (cls : src[4]? = some 2) (little : src[5]? = some 1)
    (parsed : parse src = .ok pe) (names : commandSectionNames pe.elf = .ok ())
    (kind : pe.elf.header.objType = 3)
    (body : (FileTrailer.split src pe.elf).body = src)
    (holes : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true)
    (selected : storedMode? src text pe.elf true = some out) :
    flagFile (forceArgs text dest #[file]) (forceOptions dest debug) ⟨file⟩ w =
      (publishPathOrNeeded (forceArgs text dest #[file]) (forceOptions dest debug) ⟨file⟩ src out : IO Unit) w' := by
  let a := forceArgs text dest #[file]
  let cfg := forceOptions dest debug
  have input : ordinaryPathInput a src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have chosen : preferredPathOutput a cfg src = pure out := by
    have operand : a.pathValue "--set-rpath" = some text := rfl
    have mode : cfg.forceRpath = true := rfl
    have normal : a.has "--no-clobber-old-sections" = false := rfl
    simp [preferredPathOutput,input,ioLeft,operand,mode,normal,selected,restoreOfOriginal a cfg _ _ _ body holes]
  change flagFile a cfg ⟨file⟩ w = _
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  simp only [EST.bind,read]
  have ordinary : a.ordinaryPathSet = true := rfl
  have noPrint : a.has "--print-rpath" = false := rfl
  simp [ordinaryI386Set,ordinary,noPrint,cls,little,chosen,ioLeft,ioRight,ioTry,a,cfg] at *

#print axioms restoreOfOriginal
#print axioms flagFileOfMode
end PackageRpath.Publication
