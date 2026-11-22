import CacheEntry
import Original

open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement
open EnrolledFile
namespace PrivateSpellingPublication

private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β)=k x := rfl
private theorem rightIO (k : IO α) (w : Void IO.RealWorld) : (k >>= fun x => pure x : IO α) w = k w := by
  change EST.bind k (fun x => EST.pure x) w = k w
  unfold EST.bind
  cases k w <;> rfl
private theorem ofOK (x : α) : IO.ofExcept (Except.ok (ε:=String) x) = pure x := rfl
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning
attribute [local irreducible] registeredReplacementFile commitPrepared ordinaryPathBodyFor pathBytes packageObjectReads request flagRunActions spellingPreparation
/-- Reaching the real file commit from the constructed semantic certificate. -/
theorem file (src : ByteArray) (r : Request) (ids : List ObjectId) (pairs : List Names)
    (dest : String) (files : Array String) (opts : Options) (path : System.FilePath)
    (q : NeededSpellingProof.Prepared src r.options ids) (pe : ParsedElf)
    (nonempty : pairs.isEmpty=false) (objects : ids.isEmpty=false)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ())
    (ty : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false)
    (req : request src pe.elf pairs = .ok (some r))
    (cache : ResolutionCache.cacheOwner src pe.elf = .ok none)
    (arch : linuxMips32 src=false)
    (checked : r.check (emit src (q.offer.writes q.index)) = .ok ())
    (roles : pathNameRoles (emit src (q.offer.writes q.index)) = .ok (some q.offer.meaning))
    (w z : Void IO.RealWorld) (read : IO.FS.readBinFile path w = .ok src z) :
    flagFile (args pairs dest files) opts path [] ids w =
      commitPrepared (args pairs dest files) opts path src (emit src (q.offer.writes q.index),none) z := by
  let a := args pairs dest files
  let out := emit src (q.offer.writes q.index)
  have ready := pathBytes_eq pairs dest files opts src out arch
  change pathBytes a opts src (emit src (q.offer.writes q.index)) = .ok ((emit src (q.offer.writes q.index)),none) at ready
  have ⟨ss,clear⟩ := q.freshCache
  have final : spellingPreparation a opts src pe.elf ids q.before r=.ok (out,none) := by
    simp only [spellingPreparation,cache,Bind.bind,Except.bind,Option.isNone_none,ClassView.need,
      if_true,pure,Except.pure,q.elected,q.constructed,ready,q.wire.validated,Except.mapError,
      checked,roles,beq_self_eq_true,clear,q.freshObjects,out]
    rfl
  have command : (!a.replacements.isEmpty && a.renames.isEmpty && a.flags.all (· == "--debug") &&
      a.values.all (fun x => x.1=="--output" || x.1=="--page-size")) = true := by
    change (!pairs.isEmpty && true && true && true)=true
    rw [nonempty]; rfl
  have input := CacheFile.input a src pe parsed names ty
  change request src pe.elf a.replacements = .ok (some r) at req
  change flagFile a opts path [] ids w = commitPrepared a opts path src (out,none) z
  cases ids with
  | nil => exact False.elim (Bool.noConfusion objects)
  | cons id ids =>
    rw [selected _ _ _ _ _ _ _ read]
    unfold registeredReplacementFile
    simp only [command,if_true,input,q.originalObjects,req,ofOK,leftIO,final]
    exact rightIO _ _
end PrivateSpellingPublication
