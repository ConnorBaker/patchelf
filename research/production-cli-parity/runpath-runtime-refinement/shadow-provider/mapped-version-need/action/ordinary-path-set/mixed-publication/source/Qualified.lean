import Command
import Source
open Patchelf Elf CLI ClassView StoredNeeded
namespace Mixed

/-- The action after entering the actual mixed file handler. A failed producer
    or guard has its ordinary error and no later write is scheduled. -/
def execute (src : ByteArray) (expected : List (I386Startup × I386Uses))
    (opts : Options) (file : System.FilePath) : IO Unit := do
  Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
  let candidate ← foreignPathFlags (args false) src
  let out ← IO.ofExcept (cachePublication src candidate fun _ => .error "")
  IO.ofExcept (retainRuntimeRelocations src out)
  IO.ofExcept (NeededReplacement.retainForeignOperands src out)
  IO.ofExcept (publishedMipsRoles (args false) opts src out none)
  IO.ofExcept (checkI386Imports expected out)
  publishFlagFile (args false) opts file src out none (enrolled := pathStringTag)
  if src != out then warnKeptSymbol src out

def original (src : ByteArray) : Except String (PLift (∃ before,
    i386Imports src = .ok before ∧ (∃ v ls os, view src = .ok v ∧ v.i386Pages src = some ls ∧
    v.i386ProgramRoles src ls = .ok os ∧ ∀ o ∈ os, RoleSource src names v ls o) ∧ ∀ file opts (w w' : Void IO.RealWorld),
    IO.FS.readBinFile file w = .ok src w' → opts.forceRpath = false →
    flagFile (args false) opts file w =
      execute src (replaceImportProviders names before) opts file w')) := do
  let ⟨v,hv⟩ ← marked (view src)
  if hh : src[4]? = some 1 ∧ v.linuxI386 src = true then
    let p ← sameRunpath src "$ORIGIN/a".toUTF8
    let ⟨before,hb⟩ ← marked (i386Imports src)
    let ⟨pages,hpages⟩ ← marked (pure (v.i386Pages src) : Except String _)
    let some ls := pages | throw "missing i386 pages"
    let ⟨os,hos⟩ ← marked (v.i386ProgramRoles src ls)
    let rights ← sourceRoles src names v ls os
    return ⟨by
      refine ⟨before,hb,⟨v,ls,os,hv,Except.ok.inj hpages,hos,rights.down⟩,?_⟩
      intro file opts w w' read mode
      rw [dispatch file read hh.1 opts mode p]
      have active : ordinaryI386Set {(args false) with replacements := []} src = true := by
        simp [ordinaryI386Set,show ({(args false) with replacements := []} : FlagArgs).ordinaryPathSet = true from rfl,
          hh.1,hv,Except.toOption,hh.2]
      simp only [execute,publish_winner false opts file hb active]⟩
  throw "expected Linux i386 input"

end Mixed
#print axioms Mixed.original
#eval do
  let b ← IO.FS.readBinFile "../pkg/one"
  let _ ← IO.ofExcept (Mixed.original b)
  IO.println "original qualifies at mixed flagFile"
