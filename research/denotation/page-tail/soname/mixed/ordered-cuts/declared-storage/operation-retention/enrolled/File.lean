import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace TypedAdd
def args (name : ByteArray) (dest : String) (files : Array String) : FlagArgs :=
  {values:=[("--output",.inl dest),("--add-needed",.inr name)],files}

/-- The actual final prepare for a bare native ADD accepts an arbitrary
candidate here. Earlier realization may separately validate the image. -/
theorem prepared (src out name : ByteArray) (dest : String) (files : Array String) (o : Options)
    (h : src[4]? = some 2) :
    pathBytes (args name dest files) o src out = .ok (out,none) := by
  have noM : linuxMips32 src=false := by simp [linuxMips32,h]
  have noI : ordinaryI386Imports (args name dest files) src=none := by
    simp [ordinaryI386Imports,ordinaryI386Set,h]
  have mips (act) : publishedMipsRoles (args name dest files) o src out act=.ok () := by
    simp [publishedMipsRoles,retainMipsRoles,noM]; rfl
  have ordinary : (args name dest files).ordinaryPathSet = false := rfl
  have path : (args name dest files).pathValue "--set-rpath" = none := rfl
  have fb : flagBytes (args name dest files) o src out = .ok out := by
    have edit : (args name dest files).editsSearchPath=false := rfl
    simp only [flagBytes,edit,path,Bool.false_and,Option.isSome_none,Bool.false_eq_true,if_false]
    rfl
  simp only [pathBytes,ordinary,path,noI,Bool.false_eq_true,if_false,Id.run_pure,mips,
    Option.isSome_none,Bool.and_false]
  change ((Except.ok () : Except String Unit) >>= fun _ => flagBytes (args name dest files) o src out >>= fun x => pure (x,none)) = _
  rw [fb]; rfl

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioRight (x : IO α) : (x >>= pure)=x := by
  funext w; change EST.bind x _ w=x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem caught (x : α) (f : IO.Error → IO α) : tryCatch (pure x : IO α) f = pure x := rfl
private theorem after (q : IO α) (f : Except IO.Error α → IO β)
    (h : q u = .ok x z) : ((liftM q.toBaseIO : IO (Except IO.Error α)) >>= f) u = f (.ok x) z := by
  change EST.bind (BaseIO.toEIO (EIO.toBaseIO q)) f u = _
  simp only [EST.bind,BaseIO.toEIO,EIO.toBaseIO,h]

attribute [local irreducible] preferredPathOutput ordinaryPathBody ordinaryPathInput pathOrNeededBytes pathBytes commitPrepared movedPublication?

/-- Condition on the typed ADD stage that actually won. The terminal action
publishes those bytes even when an independently enrolled object is damaged. -/
theorem atFile (src out name : ByteArray) (dest : String) (files : Array String) (o : Options) (path : System.FilePath)
    (read : IO.FS.readBinFile path w = .ok src u)
    (cls : src[4]? = some 2) (le : src[5]? = some 1)
    (parsed : parse src = .ok pe) (names : commandSectionNames pe.elf = .ok ())
    (kind : pe.elf.header.objType = 3)
    (realized : ordinaryPathBody (args name dest files) o src false pe u = .ok out z) :
    flagFile (args name dest files) o path w = commitPrepared (args name dest files) o path src (out,none) z := by
  have acquired : ordinaryPathInput (args name dest files) src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have noClass (m : Bool) : classFlags (args name dest files) m=false := by cases m <;> rfl
  have noMips : linuxMips32 src=false := by simp [linuxMips32,cls]
  have final := prepared src out name dest files o cls
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w = _
  dsimp only [args,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.value,
    FlagArgs.ordinaryPathSet,List.lookup] at *
  simp only [EST.bind,read]
  simp [ordinaryI386Set,cls,le,noMips,noClass,acquired,ioLeft,ioRight,caught,List.lookup]
  rw [after _ _ realized]
  simp [final]
end TypedAdd
