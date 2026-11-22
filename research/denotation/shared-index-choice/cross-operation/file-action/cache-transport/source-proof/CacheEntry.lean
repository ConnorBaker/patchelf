import Selected
import CacheBody
import CacheFrame
open Patchelf Elf CLI ClassView NeededReplacement StoredNeeded
open EnrolledFile
namespace CacheFile
private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β)=k x := rfl
private theorem ofOK (x : α) : IO.ofExcept (Except.ok (ε:=String) x) = pure x := rfl
theorem input (a : FlagArgs) (src : ByteArray) (pe : ParsedElf) (h : parse src=.ok pe)
    (names : commandSectionNames pe.elf=.ok ())
    (ty : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false) :
    ordinaryPathInput a src = pure pe := by
  simp only [ordinaryPathInput,h,Except.mapError,ofOK,leftIO,names,ty,Bool.false_eq_true,if_false]
attribute [local irreducible] registeredReplacementFile commitPrepared ordinaryPathBodyFor pathBytes packageObjectReads request flagRunActions
theorem issued (pairs : List Names) (dest : String) (files : Array String) (opts : Options)
    (path : System.FilePath) (src out : ByteArray) (ids : List ObjectId) (pe : ParsedElf)
    (old now : PackageObjectReads) (moved : List ObjectId) (r : Request)
    (nonempty : pairs.isEmpty=false) (objects : ids.isEmpty=false)
    (parsed : ordinaryPathInput (args pairs dest files) src=pure pe)
    (elect : packageObjectReads src ids=.ok old)
    (requested : request src pe.elf pairs=.ok (some r))
    (body : ordinaryPathBodyFor (args pairs dest files) opts src false pe (some old.frame) (some (rebase src ids old))=pure (out,some moved))
    (arch : linuxMips32 src=false) (runtime : r.hasRuntime=true)
    (observed : interpret out=.ok r.wanted)
    (fresh : packageObjectReads out moved=.ok now) (preserved : now.meaning out=old.meaning src)
    (w z : Void IO.RealWorld) (read : IO.FS.readBinFile path w = .ok src z) :
    flagFile (args pairs dest files) opts path [] ids w =
      commitPrepared (args pairs dest files) opts path src (out,none) z := by
  let a := args pairs dest files
  have command : (!a.replacements.isEmpty && a.renames.isEmpty && a.flags.all (· == "--debug") &&
      a.values.all (fun x => x.1=="--output" || x.1=="--page-size")) = true := by
    change (!pairs.isEmpty && true && true && true)=true
    rw [nonempty]; rfl
  have check : r.check out=.ok () := by
    simp [Request.check,checkObservation,runtime,observed,bind,Except.bind,pure,Except.pure]
  have ready := pathBytes_eq pairs dest files opts src out arch
  have same := reopen fresh preserved
  change ordinaryPathInput a src=pure pe at parsed
  change ordinaryPathBodyFor a opts src false pe (some old.frame) (some (rebase src ids old))=pure (out,some moved) at body
  change pathBytes a opts src out=.ok (out,none) at ready
  change request src pe.elf a.replacements=.ok (some r) at requested
  change flagFile a opts path [] ids w = commitPrepared a opts path src (out,none) z
  cases ids with
  | nil => exact False.elim (Bool.noConfusion objects)
  | cons id ids =>
   rw [selected _ _ _ _ _ _ _ read]
   unfold registeredReplacementFile
   simp only [command,if_true,parsed,elect,ofOK,leftIO,requested]
   conv => lhs; whnf; arg 2; change ordinaryPathBodyFor a opts src false pe (some old.frame) (some (rebase src (id::ids) old)) z; rw [body]; whnf
   simp only [ready,check,Option.getD_some,same,ofOK,leftIO]
   rfl
end CacheFile
