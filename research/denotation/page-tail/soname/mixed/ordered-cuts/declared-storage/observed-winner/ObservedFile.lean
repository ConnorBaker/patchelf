import BareRoute
import ClassDecision
import ReadWinner
open Patchelf Elf ClassView CLI Moved.Publication Winner
namespace BareRunpath

/-- Full and narrow publication use the same actual reader with a bare path argument.
The successful remaining offer guarantees progress if all earlier publication attempts decline. -/
theorem fileObserved (src raw : ByteArray) (d f : String) (o : Options) (pe : ParsedElf)
    (w u : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨f⟩ w=.ok src u)
    (role : Winner.Source src raw s o.forceRpath) (mode : o.forceRpath=false) (page : o.pageSize=none)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (movable : movablePath? (args raw d f) o src=some raw)
    (moved : movedPublication? (args raw d f) o src pe.elf raw=some (.ok last))
    (fallback : Winner.Observed src raw s o.forceRpath last) :
    (∃ pair v, Winner.Observed src raw s o.forceRpath pair ∧
      flagFile (args raw d f) o ⟨f⟩ w=commitPrepared (args raw d f) o ⟨f⟩ src pair v) ∨
    ∃ x e v, offered src raw=some x ∧
      Log.debug "using class-indexed DYNAMIC path realization" (outcome (preferredPathOutput (args raw d f) o src u)).2=.error e v ∧
      flagFile (args raw d f) o ⟨f⟩ w=.error e v := by
  have route := onceReady src raw d f o pe w u read role.cls role.little mode page movable rfl parsed names kind moved
  have full (x pair) (h : pathOrNeededBytes (args raw d f) o src x=.ok pair) :=
    Winner.readFull (dest:=d) (files:=#[f]) role h
  have narrow (x pair) (h : pathBytes (args raw d f) o src x=.ok pair) :=
    Winner.readWinner (dest:=d) (files:=#[f]) role h
  rcases Winner.chooser (args raw d f) o ⟨f⟩ src raw pe last u _ fallback full narrow (offered src raw)
    with ⟨pair,v,_,seen,done⟩ | ⟨x,e,v,offer,failed,_,done⟩
  · exact .inl ⟨pair,v,seen,route.trans done⟩
  · exact .inr ⟨x,e,v,offer,failed,route.trans done⟩

end BareRunpath
