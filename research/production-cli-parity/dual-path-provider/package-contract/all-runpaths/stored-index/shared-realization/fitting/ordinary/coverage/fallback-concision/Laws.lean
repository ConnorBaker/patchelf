module
public import Compare
@[expose] public section
namespace Patchelf.CLI.FallbackComparison
open Patchelf.Elf

def oldEnd (out : ByteArray) : Except String ByteArray := do
  match validateBytes out with
  | .error err => throw err.message
  | .ok _ => pure ()
  let parsedOut ← (parse out).mapError parseErrorMessage
  ClassView.need ((ResolutionCache.cacheOwner out parsedOut.elf).toOption == some none)
    "pool move requires emitted cache absence"
  return out

def newEnd (out : ByteArray) : Except String ByteArray := do
  let pe ← (parse out).mapError (fun err => (ValidateFailure.parseFailed err).message)
  let _ ← (validateImageSections out pe.elf).mapError (·.message)
  ClassView.need ((ResolutionCache.cacheOwner out pe.elf).toOption == some none)
    "pool move requires emitted cache absence"
  return out

def core (input : ByteArray) (e : ElfFile) (raw : ByteArray) (arch : Bool)
    (valid : Except String Unit) (finish : ByteArray → Except String ByteArray) : Except String ByteArray := do
  ClassView.need ((ResolutionCache.cacheOwner input e).toOption == some none)
    "pool move requires source cache absence"
  ClassView.need arch "unsupported pool-move source"
  let _ ← valid
  let some source ← ClassView.pathNameSource input | throw "missing source path roles"
  ClassView.need (ClassView.MappedPathSet.supported source true) "unsupported moved-pool cleanup source"
  let out ← ClassView.MappedPathSet.moveRawPool input source raw true
  let some target ← ClassView.pathNameSource out | throw "missing moved path roles"
  ClassView.need (ClassView.MappedPathSet.supported target true) "unsupported moved-pool cleanup target"
  let out ← ClassView.MappedPathSet.cleanup input source out (moved := true)
  let out ← ClassView.MappedPathSet.check input source raw true out
  let body := (FileTrailer.split input e).body.size
  ClassView.need (out.size == input.size && out.extract body out.size == input.extract body input.size)
    "pool move changes file trailer"
  finish out

theorem okBind {α β ε} (v : α) (f : α → Except ε β) : (Except.ok v >>= f) = f v := rfl

theorem ends (out : ByteArray) : oldEnd out = newEnd out := by
  cases h : parse out with
  | error err => simp [oldEnd, newEnd, validateBytes, h, Except.mapError]; rfl
  | ok pe => cases v : validateImageSections out pe.elf <;>
      simp [oldEnd, newEnd, validateBytes, h, v, Except.mapError, okBind] <;> rfl

theorem moves (p : parse input = .ok pe) (n : commandSectionNames pe.elf = .ok ())
    (k : (pe.elf.header.objType == 2 || pe.elf.header.objType == 3) = true) :
    coldMove input raw = moveOrdinaryPool input pe.elf raw := by
  change coldMove input raw = core input pe.elf raw _ _ newEnd
  rw [show newEnd = oldEnd from (funext ends).symm]
  unfold coldMove core validateBytes
  cases v : validateImageSections input pe.elf <;>
    simp only [p, Except.mapError, okBind, n, k, Bool.and_true, v] <;> rfl
end Patchelf.CLI.FallbackComparison

