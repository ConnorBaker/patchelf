import NormalFlags
import NeededAction
import RemovalAction
namespace Patchelf.Research.RawNeededCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI

instance (src : ByteArray) : Decidable (NonMips src) := by unfold NonMips; infer_instance

structure AddSource (src text : ByteArray) where
  core : RawNeeded.StoredSource src text
  cache : CacheFrame src core.words
  foreign : (src[4]? == some 1 || src[5]? == some 2) = true
  machine : NonMips src

structure RemoveSource (src text : ByteArray) where
  core : RawNeeded.RemovalSource src [text]
  cache : CacheFrame src core.plan.words
  foreign : (src[4]? == some 1 || src[5]? == some 2) = true
  machine : NonMips src

def qualifyAdd (src text : ByteArray) : Except String (AddSource src text) := do
  let core ← RawNeeded.qualifyStored src text
  let cache ← qualifyCache src core.words
  if foreign : (src[4]? == some 1 || src[5]? == some 2) = true then
    if machine : NonMips src then .ok ⟨core,cache,foreign,machine⟩
    else .error "normal stored NEEDED proof excludes MIPS"
  else .error "normal stored NEEDED proof requires the foreign route"

def qualifyRemove (src text : ByteArray) : Except String (RemoveSource src text) := do
  let core ← RawNeeded.qualifyRemoval src [text]
  let cache ← qualifyCache src core.plan.words
  if foreign : (src[4]? == some 1 || src[5]? == some 2) = true then
    if machine : NonMips src then .ok ⟨core,cache,foreign,machine⟩
    else .error "normal stored NEEDED proof excludes MIPS"
  else .error "normal stored NEEDED proof requires the foreign route"

theorem add_reached (s : AddSource src text) (dest : String) (opts : Options)
    (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile (request true text dest) opts path w₀ =
      publishFlagFile (request true text dest) opts path src (emit src s.core.words) none w₁ :=
  flagFile_reached true text dest opts path src src s.core.words w₀ w₁ read s.foreign
    RawNeeded.remove_empty (RawNeeded.add_stored s.core _ false) s.cache s.machine

theorem remove_reached (s : RemoveSource src text) (dest : String) (opts : Options)
    (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile (request false text dest) opts path w₀ =
      publishFlagFile (request false text dest) opts path src (emit src s.core.plan.words) none w₁ :=
  flagFile_reached false text dest opts path src (emit src s.core.plan.words) s.core.plan.words
    w₀ w₁ read s.foreign (RawNeeded.remove_computes s.core) RawNeeded.add_empty s.cache s.machine

private theorem io_pure_bind (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem io_unit_bind (x : IO Unit) : (do x; pure ()) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w with
  | ok a w' => cases a; simp only [EST.bind,h]; rfl
  | error e w' => simp only [EST.bind,h]
private theorem id_pure (x : α) : (pure x : Id α) = x := rfl

/-- Unchanged bytes do not introduce a cache-absence condition absent from the command. -/
theorem publish_identity (adding : Bool) (text : ByteArray) (dest : String)
    (opts : Options) (path : System.FilePath) (src : ByteArray) (machine : NonMips src) :
    publishPathOrNeeded (request adding text dest) opts path src src =
      publishFlagFile (request adding text dest) opts path src src := by
  have self : (src == src) = true := by
    cases src with | mk a => exact beq_self_eq_true a
  have bself : (src != src) = false := by
    change (!(src == src)) = false
    rw [self]
    rfl
  have m := nonMips_skip machine src
  cases adding <;>
    simp [publishPathOrNeeded,publishPathFile,request,operation,bself,
      FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,
      FlagArgs.bytesValue,FlagArgs.byteStrings,List.lookup,Id.run,id_pure,m,io_pure_bind,io_unit_bind,
      IO.ofExcept]

theorem remove_noop_reached (dest : String) (opts : Options) (path : System.FilePath)
    (src text : ByteArray) (plan : NeededRemovalPlan src)
    (prepared : planNeededRemoval src [text] false = .ok plan)
    (unchanged : (keptDynamicStrings [text] false plan.before == plan.before) = true)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) (machine : NonMips src)
    (w₀ w₁ : Void IO.RealWorld) (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile (request false text dest) opts path w₀ =
      publishFlagFile (request false text dest) opts path src src none w₁ := by
  rw [flagFile_core false text dest opts path src src src w₀ w₁ read foreign machine
    (RawNeeded.remove_unchanged prepared unchanged) RawNeeded.add_empty]
  exact congrFun (publish_identity false text dest opts path src machine) w₁

end Patchelf.Research.RawNeededCommand
