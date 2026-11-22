import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
namespace BareRunpath

def args (raw : ByteArray) (dest file : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--set-rpath",.inr raw)], files := #[file]}

def classCandidate (src raw : ByteArray) (page : Option Nat) := do
  let e ← PathOccurrences.evidence src raw false
  e.place src raw false page fun p => setClassPath src raw false none (p.getD 4096) false

def prepare (a : FlagArgs) (o : Options) (s : ByteArray) (e : ElfFile) (out : ByteArray) := do
  let (bytes,warning) ← pathOrNeededBytes a o s out
  if bytes != s then
    let reads := pathProgramReads s e
    if !reads.isEmpty then
      let target ← (parse bytes).mapError parseErrorMessage
      let kept ← restorePathProgramReadsIn reads target.elf bytes
      need (kept == bytes) "pool placement changes a retained program payload"
    checkMappedNotes e s bytes
  return (bytes,warning)

theorem unforced (mode : o.forceRpath=false) :
    movedPublication? a o s e raw =
      (separateOrdinaryPool o s e raw false).toOption.map (prepare a o s e) := by
  cases h : separateOrdinaryPool o s e raw false <;> simp only [movedPublication?,mode,Bool.not_false,if_true,Option.any_none,Bool.false_eq_true,if_false,h,Except.toOption,Option.map,Option.merge] <;> 
  rfl

def recover (a : FlagArgs) (o : Options) (file : System.FilePath) (s : ByteArray) (ordinary : IO.Error)
    (next : Option (Except String (ByteArray × Option ByteArray))) : IO Unit :=
  match next with
  | none => throw ordinary
  | some (.error why) => throw (IO.userError why)
  | some (.ok pair) => commitPrepared a o file s pair

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w; change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem caught (x : α) (f : IO.Error → IO α) : tryCatch (pure x : IO α) f = pure x := rfl
private theorem trying (q : IO ByteArray) (u : Void IO.RealWorld) (f : Option ByteArray → IO Unit)
    (err : q u = .error msg v) :
    ((try pure (some (← q)) catch _ => pure none) >>= f) u = f none v := by
  change EST.bind (EST.tryCatch (EST.bind q _) _) _ u = _
  simp only [EST.bind,EST.tryCatch,err]; rfl

private theorem liftedError (q : IO α) (f : Except IO.Error α → IO β)
    (h : q v = .error e z) :
    ((liftM q.toBaseIO : IO (Except IO.Error α)) >>= f) v = f (.error e) z := by
  change EST.bind (BaseIO.toEIO (EIO.toBaseIO q)) f v = _
  simp only [EST.bind,BaseIO.toEIO,EIO.toBaseIO,h]

attribute [local irreducible] preferredPathOutput ordinaryPathBody ordinaryPathInput
  pathOrNeededBytes pathBytes commitPrepared movedPublication? PathOccurrences.evidence PathOccurrences.Evidence.place
  foreignPathFlags Log.debug view View.runtimeCacheNotes parse validateBytes setClassPath classCandidate movablePath?

theorem afterEarlier (src raw : ByteArray) (dest file : String) (o : Options) (pe : ParsedElf)
    (w u v z : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src u)
    (cls : src[4]?=some 2) (le : src[5]?=some 1) (mode : o.forceRpath=false)
    (original : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (movable : movablePath? (args raw dest file) o src=some raw)
    (preferred : preferredPathOutput (args raw dest file) o src u=.error prefWhy v)
    (classed : classCandidate src raw o.pageSize=.error classWhy)
    (ordinary : ordinaryPathBody (args raw dest file) o src false pe v=.error ordinaryWhy z) :
    flagFile (args raw dest file) o ⟨file⟩ w =
      recover (args raw dest file) o ⟨file⟩ src ordinaryWhy
        ((separateOrdinaryPool o src pe.elf raw false).toOption.map (prepare (args raw dest file) o src pe.elf)) z := by
  let a := args raw dest file
  have acquired : ordinaryPathInput a src=pure pe := by
    simp [ordinaryPathInput,original,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have noClass : ∀ m, classFlags a m=false := by intro m; cases m <;> rfl
  have noMips : linuxMips32 src=false := by simp [linuxMips32,cls]
  have first := fun k => trying (preferredPathOutput a o src) u k preferred
  rw [← unforced mode]
  unfold classCandidate at classed
  simp only [a,args] at acquired noClass first movable ordinary ⊢
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  dsimp only [FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.value,FlagArgs.ordinaryPathSet,
    List.lookup,FlagArgs.pathValue] at *
  simp only [EST.bind,read]
  simp [ordinaryI386Set,cls,le,noMips,noClass,first,acquired,classed,mode,FlagArgs.ordinaryPathSet,
    FlagArgs.pathValue,List.lookup,ioLeft,ioRight,caught,movable]
  rw [liftedError _ _ ordinary]
  cases h : movedPublication? (args raw dest file) o src pe.elf raw with
  | none => simp only [args] at h; rw [h]; rfl
  | some r => simp only [args] at h; rw [h]; cases r <;> rfl

end BareRunpath
