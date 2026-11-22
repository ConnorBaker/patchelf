import OrdinaryPublication
open Patchelf Elf ClassView CLI MappedPathSet PackageRpath.Publication
namespace Moved.Publication

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem trySome (act : IO ByteArray) (k : Option ByteArray → IO Unit)
    (w v : Void IO.RealWorld) (ok : act w=.ok out v) :
    ((try pure (some (← act)) catch _ => pure none : IO (Option ByteArray)) >>= k) w = k (some out) v := by
  change EST.bind (EST.tryCatch (EST.bind act _) _) k w = _
  simp only [EST.bind,EST.tryCatch,ok]
  rfl

attribute [local irreducible] preferredPathOutput publishPathOrNeeded

/-- A winning preferred choice may realize any layout licensed by the same
    consumer equation and publication resources. It ends the actual search. -/
theorem preferred (src raw out : ByteArray) (dest file : String) (opts : Options) (s : PathNameSource)
    (w readWorld chosenWorld : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src readWorld)
    (cls : src[4]?=some 2) (little : src[5]?=some 1) (machine : src[18]?=some 183)
    (plain : raw.data.contains 0=false) (single : PathOccurrences.multiple s=false)
    (original : pathNameSource src=.ok (some s))
    (roles : PathOccurrences.evidence src raw opts.forceRpath=.ok (.registered (some s)))
    (win : preferredPathOutput (forceArgs raw dest #[file]) opts src readWorld=.ok out chosenWorld)
    (changed : out≠src) (observed : check src s raw opts.forceRpath out=.ok out)
    (os : ∃ a b, osPathPayloads src=.ok a ∧ osPathPayloads out=.ok b ∧ (a == b)=true) :
    flagFile (forceArgs raw dest #[file]) opts ⟨file⟩ w =
      (do writeOutput (opts.outputPath.getD ⟨file⟩) out; warnKeptSymbol src out : IO Unit) chosenWorld := by
  apply Eq.trans _ (congrFun (publish raw src out s dest #[file] opts ⟨file⟩ cls little machine
    plain single original roles changed observed os) chosenWorld)
  have choice := fun k => trySome _ k _ _ win
  let a := forceArgs raw dest #[file]
  have ordinary : a.ordinaryPathSet=true := rfl
  have quiet : a.has "--print-rpath"=false := rfl
  change flagFile a opts ⟨file⟩ w = _
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  simp only [EST.bind,read]
  simp [ordinaryI386Set,cls,little,ordinary,quiet,choice,ioLeft,ioRight,a]
end Moved.Publication
