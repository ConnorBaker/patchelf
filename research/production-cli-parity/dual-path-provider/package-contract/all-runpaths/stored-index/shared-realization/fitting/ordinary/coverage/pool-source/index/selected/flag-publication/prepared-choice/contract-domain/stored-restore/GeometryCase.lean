import SourceLayout
open Patchelf Elf ClassView CLI
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source")
  let b ← IO.FS.readBinFile file
  let raw := "$ORIGIN/../lib".toUTF8
  let pe ← IO.ofExcept ((parse b).mapError reprStr)
  let e := pe.elf
  let p ← IO.ofExcept (StoredPolicy.sourceLayout b raw e)
  let (out,i,lo,hi) := p.val
  let .ok (.bytes actual) := replaceMultiplePathsBytes {forceRpath:=true} b e raw | throw (IO.userError "ordinary stage failed")
  IO.println s!"source-only layout row {i} capacity [{lo},{hi}), bytes {out.size}, real ordinary agrees {out==actual}"
  let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "no source")
  let enrolled ← IO.ofExcept (PathOccurrences.evidence b raw true)
  let rs := (ResolutionCache.cacheOwner b e).toOption == some none &&
    (s.view.runtimeCacheNotes b).toOption.any List.isEmpty && (pathProgramReads b e).isEmpty
  let supported := ClassView.MappedPathSet.supported s
  let bounded := ClassView.MappedPathSet.bounded s
  let policy := ClassView.MappedPathSet.check b s raw true out
  let original := ClassView.MappedPathSet.check b s raw true b
  let oldOS ← IO.ofExcept (osPathPayloads b)
  let newOS ← IO.ofExcept (osPathPayloads out)
  IO.println s!"registered singleton {match enrolled with | .registered (some _) => !PathOccurrences.multiple s | _ => false}, requested change {(!original.isOk)}, original rights {rs}, cleanup skipped {!(supported && bounded)}, fresh check agrees {policy.toOption==some out}, valid {(validateBytes out).isOk}, OS agree {oldOS==newOS}"
