import ReachedCommit
import OneFile
open Patchelf Elf ClassView CLI BareRunpath
namespace OrdinaryImage

/-- The full command after the earlier candidate outcomes, including destination and diagnostics. -/
theorem mainAt (p : Published src raw dest "input.elf") (word : String) (wi wp w₁ w₂ w u v z : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true wi=.ok raw wp) (literal : dest.startsWith "@"=false) (named : dest≠"")
    (env : IO.getEnv "PATCHELF_DEBUG" wp=⟨none,w₁⟩)
    (enable : Log.setEnabled false w₁=.ok () w₂) (log : Log.debug "processing input.elf" w₂=.ok () w)
    (read : IO.FS.readBinFile "input.elf" w=.ok src u) (cls : src[4]?=some 2) (le : src[5]?=some 1)
    (names : commandSectionNames p.result.cut.parsed.elf=.ok ()) (kind : p.result.cut.parsed.elf.header.objType=3)
    (movable : movablePath? (args raw dest "input.elf") (opts dest) src=some raw)
    (preferred : preferredPathOutput (args raw dest "input.elf") (opts dest) src u=.error prefWhy v)
    (classed : classCandidate src raw none=.error classWhy)
    (ordinary : ordinaryPathBody (args raw dest "input.elf") (opts dest) src false p.result.cut.parsed v=.error why z) :
    main (argv word dest) wi = (do
      try
        commitPrepared (args raw dest "input.elf") (opts dest) "input.elf" src (p.result.final.clean,some p.result.final.clean)
        return (0 : UInt32)
      catch e =>
        IO.eprintln s!"patchelf: {e}"
        return (1 : UInt32) : IO UInt32) z :=
  enabledFile word dest raw _ wi wp w₁ w₂ w z resolved literal named env enable log
    (commitAt p w u v z read cls le names kind movable preferred classed ordinary)
end OrdinaryImage
