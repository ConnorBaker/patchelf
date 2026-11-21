import FitSourceIngress
import FittedPayload
import FittedFile
import OrdinaryCleanup

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet StoredNeeded
open CanonicalFitting
namespace PackageRpath.Ordinary
open Fitting Publication

/-- A successful read of this source enters the specified file actions with these bytes. -/
def Writes (src text out : ByteArray) : Prop :=
  ∀ (dest file : String) (debug : Bool) (w w' : Void IO.RealWorld),
    IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
    flagFile (forceArgs text dest #[file]) (forceOptions dest debug) ⟨file⟩ w =
      (do writeOutput ((forceOptions dest debug).outputPath.getD ⟨file⟩) out
          warnKeptSymbol src out : IO Unit) w'

structure Result (src text : ByteArray) (keep : List Span) where
  bytes : ByteArray
  effect : Stored.Effect src text bytes keep
  valid : validateBytes bytes = .ok ()
  payload : Payload.Observed src bytes
  writes : Writes src text bytes

private def unread (s : PathNameSource) :=
  s.worlds.any fun (_,rs) => rs.any fun r =>
    r.strings.any fun (tag,t) => pathTag tag && t.isNone

private theorem registered (cap : pathNameSource src = .ok (some s)) (names : unread s = false) :
    PathOccurrences.evidence src text true = .ok (.registered (some s)) := by
  unfold unread at names
  simp only [PathOccurrences.evidence,cap,Option.any_some,names,Bool.false_and,Bool.false_eq_true,if_false]
  rfl

/-- Original file and invocation restrictions outside the fitting choice. -/
structure FileFacts (src : ByteArray) (pe : ParsedElf) (roles : PathNameSource) : Prop where
  cls : src[4]? = some 2
  little : src[5]? = some 1
  machine : src[18]? = some 183
  kind : pe.elf.header.objType = 3
  names : commandSectionNames pe.elf = .ok ()
  holes : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true
  single : PathOccurrences.multiple roles = false
  paths : unread roles = false
  cleanup : supported roles = false ∨ bounded roles = false

def fileFacts (src : ByteArray) (pe : ParsedElf) (roles : PathNameSource) :
    Except String (PLift (FileFacts src pe roles)) := do
  let ⟨(),names⟩ ← StoredNeeded.marked (commandSectionNames pe.elf)
  if h : src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183 ∧ pe.elf.header.objType = 3 ∧
      ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true ∧
      PathOccurrences.multiple roles = false ∧ unread roles = false ∧
      (supported roles = false ∨ bounded roles = false) then
    return ⟨by
      obtain ⟨cls,little,machine,kind,holes,single,paths,cleanup⟩ := h
      exact ⟨cls,little,machine,kind,names,holes,single,paths,cleanup⟩⟩
  throw "expected native ELF64 AArch64 shared image, zero holes, readable single paths and skipped cleanup"

theorem firstChoice (rights : Ingress.Original src text pe.elf s true i)
    (facts : FileFacts src pe s)
    (fitted : replaceMultiplePathsBytes {forceRpath := true} src pe.elf text = .ok (.bytes out))
    (checked : check src s text true out = .ok out) (valid : validateBytes out = .ok ()) :
    storedMode? src text pe.elf true = some out := by
  have finished := (finishOnOriginal src out text s true facts.cleanup).trans checked
  have occurrence := occurrence_of_check rights.plain facts.single checked
  rw [rights.fitted fitted]
  simp [Ingress.afterFit,finished,valid,occurrence,guard,pure,Except.isOk,Except.toBool,Except.toOption]

theorem commandOfMode (input : parse src = .ok pe) (rights : Ingress.Original src text pe.elf s true i)
    (facts : FileFacts src pe s) (observed : Payload.Observed src out) (changed : src ≠ out)
    (checked : check src s text true out = .ok out) (chosen : storedMode? src text pe.elf true = some out) :
    Writes src text out := by
  intro dest file debug w w' read
  rw [flagFileOfMode src out text pe dest file debug w w' read facts.cls facts.little input facts.names
    facts.kind rights.whole_body facts.holes chosen]
  rw [publish text src out s dest #[file] (forceOptions dest debug) ⟨file⟩ facts.cls facts.little facts.machine
    rights.plain facts.single rights.capture (registered rights.capture facts.paths) changed.symm checked observed]

end PackageRpath.Ordinary
#print axioms PackageRpath.Ordinary.commandOfMode
