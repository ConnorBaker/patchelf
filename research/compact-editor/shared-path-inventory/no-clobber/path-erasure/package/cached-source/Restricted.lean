import Original
import NixPackage
import Snapshot
open Editor Header Dynamic ResolutionSearch CommandLaw FileReading CachedSource
open private Command Word Word.text Word.bytes options fileEdit argument afterInterpreterPrint withHeader from Main
set_option linter.unusedSimpArgs false
namespace CachedSource

def argv (file allowed : String) :=
  ["--no-clobber-old-sections","--allowed-rpath-prefixes",allowed,"--shrink-rpath","--build-resolution-cache",file]

private def config (file allowed : String) :=
  { CommandView.mk (fileCommand (some file) true none (keepOld := true) (shrinking := true))
    with prefixes := SearchPath.components allowed.toUTF8 }.toCommand

private theorem opts (file allowed : String) (plain : file.startsWith "-" = false) :
    textOptions start (argv file allowed) = pure (some (config file allowed)) := by
  parseFileOptions plain [argv,config]

private theorem buildChanged {src out : ByteArray}
    (sn : Snapshot P ns hint readable) (names : namedNames? src = .ok (some ns))
    (resolved : resolve (m := Id) hint readable ns = .ok desc)
    (publishes : ResolutionNote.publish src desc none = .ok out) :
    Observes P (ResolutionCache.build src none none) out := by
  simp only [ResolutionCache.build,names,IO.ofExcept,pure_bind]
  apply Observes.bind (g := fun _ => out) (resolved ▸ sn.observed none)
  simp only [publishes,IO.ofExcept,pure_bind]
  exact .pure

/-- Name/byte resources after the two source-chosen phases of the final publisher. -/
structure Final (original shortened : ByteArray) (target desc : ByteArray) where
  out : ByteArray
  publish : ResolutionNote.publish shortened desc none = .ok out
  originalPool : Entry
  sourcePool : Section.namedEntry original ".dynstr".toUTF8 = .ok originalPool
  held : originalPool.file.bytes out = originalPool.file.bytes shortened
  names : Names
  after : pathNames? out = .ok (some names)
  tags : names.filter (fun row => row.1 == 15 || row.1 == 29) = [(29,target)]
  modified : out ≠ original

/-- The original's provider classifications precede the post-SHRINK cache snapshot.
    The ordinary writer, including its error handling, starts at the latter's returned world. -/
theorem restricted (file allowed : String) (r : Removed src) (target shorter : ByteArray) (f : Final src shorter target desc)
    (head : check src = .ok ()) (single : Wheel.selected r.names 29 = [r.path]) (legacy : Wheel.selected r.names 15 = [])
    (changed : r.path ≠ target) (different : shorter ≠ src)
    (edit : Dynamic.edit (emit src r.ws) (setSearchPath false target) none true = .ok shorter)
    (absent : ResolutionNote.inspect shorter = .ok ⟨none,[]⟩)
    (names : namedNames? shorter = .ok (some ns)) (resolved : resolve (m := Id) hint readable ns = .ok desc)
    (plain : file.startsWith "-" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : SearchPath.readFile file env = .ok src wr)
    (search : SearchPath.shrink (fun p => SearchPath.provider src p none) r.path (Wheel.selected r.names 1)
      (SearchPath.components allowed.toUTF8) none wr = .ok target atSnapshot)
    (sn : Snapshot P ns hint readable) (valid : P atSnapshot) :
    ∃ t, P t ∧ mainBytes ((argv file allowed).map String.toUTF8) w = writeResult file f.out t := by
  obtain ⟨t,built,ht⟩ := buildChanged sn names resolved f.publish _ valid
  have erased : ResolutionCache.edit src (fun _ => pure true) (Dynamic.edit · (setSearchPath false target) none true) = .ok shorter := by
    rw [r.resume,edit]; simp [absent,pure,Except.pure,bind,Except.bind]; rfl
  have active := Wheel.selected_runpath single
  dsimp only [Wheel.selected] at single legacy search
  change SearchPath.shrink (m := IO) _ _ _ (SearchPath.components allowed.toByteArray) none wr = _ at search
  have selectedPool : Section.namedEntry src ".dynstr".toByteArray = .ok f.originalPool := f.sourcePool
  refine ⟨t,ht,?_⟩
  rw [singleQuiet _ rfl file _ (opts file allowed plain) rfl rfl rfl quiet read]
  apply publishWrite _ (t := t)
  simp [-List.getLast?_filterMap,-beq_iff_eq,config,fileEdit,fileCommand,head,r.input.2.1,active,single,legacy,
    -bind_pure_comp,bindIO,pureIO,search,changed,beq_eq_false_iff_ne.mpr changed,erased,IO.ofExcept,bne,different,beq_eq_false_iff_ne.mpr different,
    selectedPool,built,f.held,f.after,f.tags,f.modified,beq_eq_false_iff_ne.mpr f.modified,
    show ByteArray.empty.isEmpty = true from rfl]
end CachedSource
