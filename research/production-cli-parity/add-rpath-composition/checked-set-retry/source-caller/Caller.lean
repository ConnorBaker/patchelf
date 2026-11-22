import AddRequest
open Patchelf Elf CLI
namespace AddPublication

def addArgs (component : ByteArray) (dest file : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--add-rpath",.inr component)], files := #[file]}
def setArgs (raw : ByteArray) (dest file : String) : FlagArgs :=
  {values := [("--set-rpath",.inr raw),("--output",.inl dest)], files := #[file]}

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

def retry (a set : FlagArgs) (opts : Options) (file : System.FilePath) (input : ByteArray) (choose : IO ByteArray) (why : IO.Error) : IO Unit := do
  if (why matches .userError _) then
    match ← choose.toBaseIO with
    | .error (.userError _) => pure ()
    | .error err => throw err
    | .ok out =>
      if let .ok (bytes,_) := pathOrNeededBytes set opts input out then
        return ← commitPrepared a opts file input (bytes,none)
  throw why

def fromRead (a set : FlagArgs) (opts : Options) (file : System.FilePath) (input : ByteArray) (pe : ParsedElf) (choose : IO ByteArray) : IO Unit := do
  match ← (ordinaryPathBody a opts input false pe).toBaseIO with
  | .ok out =>
    match pathBytes a opts input out with
    | .ok bytes => commitPrepared a opts file input bytes
    | .error why => retry a set opts file input choose (IO.userError why)
  | .error why => retry a set opts file input choose why

attribute [local irreducible] preferredPathOutput ordinaryPathBody pathOrNeededBytes commitPrepared pathBytes
  movedPublication? parse addPathSet? classActions

private theorem catchPure (x : α) (h : IO.Error → IO α) : tryCatch (pure x : IO α) h = pure x := rfl

theorem reached (set : FlagArgs) (src component : ByteArray) (dest file : String) (opts : Options) (pe : ParsedElf)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src w')
    (wide : src[4]?=some 2) (little : src[5]?=some 1)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (fromSource : addPathSet? (addArgs component dest file) src pe.elf=some set) :
    flagFile (addArgs component dest file) opts ⟨file⟩ w =
      fromRead (addArgs component dest file) set opts ⟨file⟩ src pe (preferredPathOutput set opts src) w' := by
  let a := addArgs component dest file
  have original : ordinaryPathInput a src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have noClass : ∀ m, classFlags a m=false := by intro m; cases m <;> rfl
  have noMove : movablePath? a opts src=none := by
    simp [movablePath?,a,addArgs,FlagArgs.ordinaryPathSet,FlagArgs.pathValue,List.lookup,guard]
  have notMips : ClassView.linuxMips32 src=false := by simp [ClassView.linuxMips32,wide]
  change flagFile a opts ⟨file⟩ w=_
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w=_
  simp only [EST.bind,read]
  simp only [a,addArgs] at noClass noMove original fromSource
  simp [wide,little,ordinaryI386Set,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,
    FlagArgs.bytesValue,List.lookup,original,noClass,noMove,notMips,fromSource,addArgs,a,ioLeft,ioRight,
    fromRead,retry,catchPure]
  rfl

end AddPublication
