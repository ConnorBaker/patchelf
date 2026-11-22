import Prepared
open Patchelf Elf ClassView CLI BareRunpath
namespace OrdinaryImage
abbrev opts (dest : String) : Options := {outputPath:=some ⟨dest⟩}

/-- The real file action at the reached fallback, with the actual World of a failed ordinary body. -/
theorem commitAt (p : Published src raw dest file) (w u v z : Void IO.RealWorld)
    (read : IO.FS.readBinFile ⟨file⟩ w=.ok src u) (class64 : src[4]?=some 2) (little : src[5]?=some 1)
    (names : commandSectionNames p.result.cut.parsed.elf=.ok ()) (dyn : p.result.cut.parsed.elf.header.objType=3)
    (movable : movablePath? (args raw dest file) (opts dest) src=some raw)
    (preferred : preferredPathOutput (args raw dest file) (opts dest) src u=.error prefWhy v)
    (classed : classCandidate src raw none=.error classWhy)
    (ordinary : ordinaryPathBody (args raw dest file) (opts dest) src false p.result.cut.parsed v=.error why z) :
    flagFile (args raw dest file) (opts dest) ⟨file⟩ w=
      commitPrepared (args raw dest file) (opts dest) ⟨file⟩ src (p.result.final.clean,some p.result.final.clean) z := by
  rw [afterEarlier src raw dest file (opts dest) p.result.cut.parsed w u v z read class64 little rfl
    p.result.cut.parseEq names dyn movable preferred classed ordinary]
  change recover _ _ _ _ why ((separateOrdinaryPool {outputPath:=some ⟨dest⟩} src _ _ false).toOption.map _) z=_
  rw [p.moves]
  change recover _ _ _ _ _ (some (prepare _ _ _ _ _)) z=_
  rw [p.prepared];rfl
end OrdinaryImage
