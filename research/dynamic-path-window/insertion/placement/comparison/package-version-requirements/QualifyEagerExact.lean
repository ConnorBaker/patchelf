import EagerReadyMain
import QualifyRunpath
open ElfDenotation Growth LocalRoles RoleCore

/-- The generalized source certifier specializes to the preceding eager
certifier on every byte buffer, text and chosen branch. -/
theorem qualifyEagerExact (src : Buffer) (text : Text) (fresh : Bool) :
    RelocationNames.qualifyWith src (fun p => EagerVersym.permits p.roles) text fresh =
      sourceReady src text fresh := rfl
