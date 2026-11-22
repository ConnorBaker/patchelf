import ObservedFile
import OneFile
import Prepared
open Patchelf Elf ClassView CLI BareRunpath MappedPathSet Moved.Publication
namespace OrdinaryImage

/-- Preserve the real exception handler, including an error at the destination after a write. -/
private def status (action : IO Unit) : IO UInt32 := do
  try
    action
    return 0
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return 1

theorem mainObserved (p : Published src raw dest "input.elf") (word : String) (wi wp w₁ w₂ w u : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true wi=.ok raw wp) (literal : dest.startsWith "@"=false) (named : dest≠"")
    (env : IO.getEnv "PATCHELF_DEBUG" wp=⟨none,w₁⟩)
    (enable : Log.setEnabled false w₁=.ok () w₂) (log : Log.debug "processing input.elf" w₂=.ok () w)
    (read : IO.FS.readBinFile "input.elf" w=.ok src u)
    (diff : (normalize p.result.cut.roles.meaning == setMeaning p.result.cut.roles.meaning raw false)=false)
    (names : commandSectionNames p.result.cut.parsed.elf=.ok ()) (kind : p.result.cut.parsed.elf.header.objType=3)
    (movable : movablePath? (args raw dest "input.elf") {outputPath:=some ⟨dest⟩} src=some raw) :
    let a := args raw dest "input.elf"
    let o : Options := {outputPath:=some ⟨dest⟩}
    (∃ pair v, Winner.Observed src raw p.result.cut.roles false pair ∧
      main (argv word dest) wi=status (commitPrepared a o "input.elf" src pair) v) ∨
    ∃ x e v, offered src raw=some x ∧
      Log.debug "using class-indexed DYNAMIC path realization" (outcome (preferredPathOutput a o src u)).2=.error e v ∧
      main (argv word dest) wi=status (throw e) v := by
  let o : Options := {outputPath:=some ⟨dest⟩}
  have source : Winner.Source src raw p.result.cut.roles o.forceRpath := p.changedSource diff
  have final := Winner.readFull (opts:=o) (dest:=dest) (files:=#["input.elf"]) source p.data
  have verdict := fileObserved src raw dest "input.elf" o p.result.cut.parsed w u read source rfl rfl
    p.result.cut.parseEq names kind movable p.selection final
  rcases verdict with ⟨pair,v,seen,done⟩ | ⟨x,e,v,offer,failed,done⟩
  · exact .inl ⟨pair,v,seen,enabledFile word dest raw _ wi wp w₁ w₂ w v resolved literal named env enable log done⟩
  · exact .inr ⟨x,e,v,offer,failed,enabledFile word dest raw (throw e) wi wp w₁ w₂ w v resolved literal named env enable log done⟩

end OrdinaryImage
