import ModePublication
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI Patchelf.Research.FreshPath OriginalComparison.ForceCLI
def main (files : List String) : IO Unit := do
  let t := "$ORIGIN/providers".toUTF8
  let expect :: files := files | throw (IO.userError "known publication required")
  let published ← IO.FS.readBinFile expect
  for file in files do
    let src ← IO.FS.readBinFile file
    let .ok pe := parse src | throw (IO.userError "bad ELF")
    let .ok (some roles) := pathNameSource src | throw (IO.userError "bad roles")
    let cfg := singleOptions "/tmp/unused" false
    let a := args t "/tmp/unused" #[file]
    let init := initialPathState src pe
    let (_,st) ← (flagRunActions a cfg true).run init
    let out ← ordinaryPathOutput a cfg src true
    let stat := fun (x : Except String ByteArray) => match x with
        | .ok b => s!"ok,identity={b==src},bytes={b.size}"
        | .error err => err
    let checker := PathOccurrences.check src roles t true out
    let repair := PathOccurrences.repairVersion src roles t true out
    let writer := fun (page : Option Nat) => setClassPath src t true none (page.getD 4096) false
    let fall := do (← PathOccurrences.evidence src t true).place src t true none writer
    let doneCandidate := fun candidate => candidate >>= fun candidateOut =>
      MappedPathSet.finish src roles t true candidateOut (some (PathOccurrences.repairVersion src roles t true))
    IO.println s!"multiple={PathOccurrences.multiple roles}; original={stat (MappedPathSet.check src roles t true src)}; class={stat (writer none)}; classFinished={stat (doneCandidate (writer none))}; storedFinished={stat (doneCandidate (MappedPathSet.stored src roles 15 t))}; storedMatchesPublished={(doneCandidate (MappedPathSet.stored src roles 15 t)).toOption==some published}"
    IO.println s!"{file}: ordinaryMatchesPublished={out==published}; fallbackMatchesPublished={fall.toOption==some published}; cache={reprStr ((ResolutionCache.cacheOwner src pe.elf).map (·.isSome))}; actionsIdentity={src==st.bytes}; ordinaryIdentity={src==out}; check={stat checker}; repair={stat repair}; fallback={stat fall}; ready={stat (PathOccurrences.checkOrRepair src roles t true out)}"
