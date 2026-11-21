import FitEligibility
import Canonical

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet CanonicalFitting
namespace PackageRpath.Fitting.Ingress

/-- The canonical selector returns original layout coordinates. No checker of the candidate
    is assumed; both occurrences of the original identity test are thereby eliminated. -/
theorem fromSource (a : Original src text e s force i)
    (selected : (select {forceRpath := force} src text e).map Subtype.val = .ok sel) :
    storedMode? src text e force =
      afterFit src text s force (sel.image {forceRpath := force} src text) := by
  cases h : select {forceRpath := force} src text e with
  | error err => simp [h,Except.map] at selected
  | ok out =>
    have coords : out.val = sel := by simpa [h,Except.map] using selected
    exact coords ▸ a.fitted out.property

private def readAt (err : String) (v : Except ε α) : Except String {x // v = .ok x} :=
  match v with | .ok x => .ok ⟨x,rfl⟩ | .error _ => .error err

abbrev Result (src text : ByteArray) (force : Bool) :=
  { p : ParsedElf × PathNameSource × ByteArray //
    parse src = .ok p.1 ∧ pathNameSource src = .ok (some p.2.1) ∧
    replaceMultiplePathsBytes {forceRpath := force} src p.1.elf text = .ok (.bytes p.2.2) ∧
    storedMode? src text p.1.elf force = afterFit src text p.2.1 force p.2.2 }

/-- Check the original resources with the caller's already elected roles. -/
def original (src text : ByteArray) (e : ElfFile) (s : PathNameSource) (force : Bool) (i : Nat)
    (cap : pathNameSource src = .ok (some s)) : Except String (PLift (Original src text e s force i)) := do
  if plain : text.isEmpty = false ∧ text.data.contains 0 = false then
    if changed : (normalize s.meaning).linked[i]? ≠ (setMeaning s.meaning text force).linked[i]? then
      if cover : src.size ≤ (FileTrailer.ownership src e).stop then
        if named : e.findIdxByName ResolutionCache.sectionName.toUTF8 = none then
          let ⟨[],notes⟩ ← readAt "cache note election" (s.view.runtimeCacheNotes src)
            | throw "runtime cache note"
          if reads : (pathProgramReads src e).isEmpty = true then
            return ⟨⟨cap,plain.1,plain.2,changed,cover,named,notes,reads⟩⟩
          else throw "retained program overlap"
        else throw "named cache"
      else throw "trailer beyond owned bytes"
    else throw "linked role already satisfies request or is missing"
  else throw "counted or empty request"

/-- Reproducible original-only acquisition for the changed linked occurrence at i. -/
def acquire (src text : ByteArray) (force : Bool) (i : Nat := 0) :
    Except String (Result src text force) := do
  let ⟨pe,parsed⟩ ← readAt "parser" (parse src)
  let ⟨some s,cap⟩ ← readAt "source path roles" (pathNameSource src) | throw "absent source roles"
  let rights ← original src text pe.elf s force i cap
  let ⟨sel,actual⟩ ← select {forceRpath := force} src text pe.elf
  return ⟨(pe,s,sel.image {forceRpath := force} src text),parsed,cap,actual,rights.down.fitted actual⟩

#print axioms fromSource
#print axioms acquire
end PackageRpath.Fitting.Ingress
