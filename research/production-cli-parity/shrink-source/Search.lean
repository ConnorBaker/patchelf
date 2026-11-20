import Patchelf.CLI

namespace Patchelf.Research.Shrink
open Patchelf.CLI

/-- Keep nonempty relative components literally. Absolute and empty components
    retain their position only when they satisfy a new dependency occurrence. -/
def search [Monad m] (probe : String → m Bool) (components prefixes needed : List String) : m String := do
  let mut pending := needed
  let mut result := ""
  for dir in components do
    let relative := !dir.isEmpty && !dir.startsWith "/"
    let mut keep := relative
    if !relative && (prefixes.isEmpty || prefixes.any (dir.startsWith ·)) then
      let rest ← pending.filterM fun lib => return !(← probe (dir ++ "/" ++ lib))
      keep := rest.length < pending.length
      pending := rest
    if keep then result := if result.isEmpty then dir else result ++ ":" ++ dir
  return result

def resolve (machine : UInt16) (file : String) : IO Bool :=
  return (← shrinkLibraryMachine file) == some machine

private theorem pure_bindIO (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl

private theorem assocIO (x : IO α) (f : α → IO β) (g : β → IO γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp [EST.bind,h] <;> rfl

theorem twoProviders (old lib a b : String) (machine : UInt16)
    (parts : splitColonDelimited old = [a,b])
    (aa : a.startsWith "/" = true) (bb : b.startsWith "/" = true)
    (na : a.isEmpty = false) (nb : b.isEmpty = false) :
    shrinkRpath old [lib] machine [] = search (resolve machine) [a,b] [] [lib] := by
  simp [shrinkRpath, search, resolve, parts, aa, bb, na, nb, List.forIn_cons, List.forIn_nil,
    pure_bindIO, assocIO, List.filterM]
  apply congrArg (fun k => shrinkLibraryMachine (a ++ "/" ++ lib) >>= k)
  funext first
  by_cases h : first = some machine <;>
    simp [h, pure_bindIO, assocIO, List.filterAuxM, cond_eq_ite]
  apply congrArg (fun k => shrinkLibraryMachine (b ++ "/" ++ lib) >>= k)
  funext second
  by_cases h : second = some machine <;> simp [h, pure_bindIO]
