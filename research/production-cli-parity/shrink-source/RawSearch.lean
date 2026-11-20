import Patchelf.CLI

namespace Patchelf.Research.Shrink.Raw
open Patchelf.CLI Patchelf.Elf

/-- Two alternative directories and one dependency. Each query uses the actual
    filesystem. A successful first match suppresses the second probe entirely. -/
def firstProvider (a b lib : ByteArray) (machine : UInt16) : IO ByteArray := do
  if (← ShrinkPath.libraryMachine (a.push 47 ++ lib)) == some machine then return a
  if (← ShrinkPath.libraryMachine (b.push 47 ++ lib)) == some machine then return b
  return {}

private theorem pure_bindIO (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl

private theorem assocIO (x : IO α) (f : α → IO β) (g : β → IO γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp [EST.bind,h] <;> rfl

theorem twoProviders (old lib a b : ByteArray) (machine : UInt16)
    (parts : ShrinkPath.components old = [a,b]) (aa : a[0]? = some 47) (bb : b[0]? = some 47) :
    ShrinkPath.shrink old [lib] machine [] = firstProvider a b lib machine := by
  simp [ShrinkPath.shrink, ShrinkPath.select, firstProvider, parts, aa, bb, List.forIn_cons,
    List.forIn_nil, pure_bindIO, assocIO, List.filterM]
  apply congrArg (fun k => ShrinkPath.libraryMachine (a.push 47 ++ lib) >>= k)
  funext first
  by_cases h : first = some machine <;> simp [h, cond_eq_ite, pure_bindIO, List.filterAuxM, assocIO]
  · rfl
  apply congrArg (fun k => ShrinkPath.libraryMachine (b.push 47 ++ lib) >>= k)
  funext second
  by_cases h : second = some machine <;> simp [h, pure_bindIO] <;> rfl

/-- The actual parsed legacy command on this source family. An empty selected
    list goes through byte replacement (including its retained path tag).
    There is no successful candidate or post-write premise. -/
theorem parsed_request (opts : Options) (input old lib a b : ByteArray) (pe : ParsedElf)
    (run : Run.lastDynString pe.elf .runpath = some old) (rp : Run.lastDynString pe.elf .rpath = none)
    (needs : Run.dynStrings pe.elf .needed = .ok [lib])
    (parts : ShrinkPath.components old = [a,b]) (aa : a[0]? = some 47) (bb : b[0]? = some 47) :
    shrinkRpathResult opts input pe none = (do
      try
        let path ← firstProvider a b lib pe.elf.header.machine
        pure <| if old == path && !opts.forceRpath then .ok (.bytes input)
          else legacyCacheEdit (old != path) true input pe fun bytes parsed =>
            replacePathRowsBytes opts bytes parsed.elf path
      catch err => pure (.error (.ioError err.toString))) := by
  simp [shrinkRpathResult, run, rp, needs, IO.ofExcept, pure_bindIO, twoProviders _ _ _ _ _ parts aa bb]

/-- Run the production denotation against a stable resolver and retain its
    trace of candidate opens, including repeated dependency occurrences. -/
private def trace (path : String) (prefixes needed hits : List String) : ByteArray × List ByteArray :=
  let probe := fun file => (do
    modify (· ++ [file])
    return (hits.map String.toUTF8).contains file : StateM (List ByteArray) Bool)
  (ShrinkPath.select probe (ShrinkPath.components path.toUTF8) (prefixes.map String.toUTF8)
    (needed.map String.toUTF8)).run []

#guard trace ":/later:relative" [] ["x"] ["/x"] =
    ("relative".toUTF8, ["/x".toUTF8])
#guard trace "relative::/later" [] ["x"] ["/x"] =
    ("relative:".toUTF8, ["/x".toUTF8])
#guard trace "/options:/other" ["/opt"] ["x","x"] ["/options/x"] =
    ("/options".toUTF8, ["/options/x".toUTF8,"/options/x".toUTF8])

end Patchelf.Research.Shrink.Raw
