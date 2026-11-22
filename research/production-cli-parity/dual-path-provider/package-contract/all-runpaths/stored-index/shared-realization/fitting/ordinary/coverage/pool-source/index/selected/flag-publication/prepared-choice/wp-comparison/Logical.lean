import Patchelf.CLI.Flags
import Conditions
open PublicationCheck
open Patchelf Elf CLI
namespace Logical
theorem firstMove
    (made : moveOrdinaryPool input e raw false = .ok out)
    (approved : preparePathOrNeeded a opts path input out = .ok write) :
    specifies (movedPublication? a opts path input e raw) (some (.ok write)) := by
  apply (specifies_iff ..).2
  simp [movedPublication?,ForIn.forIn,made,approved,Id.run,pure,bind]
/-- Even a produced first file loses if its complete publication guard fails. -/
theorem secondMove
    (prior : moveOrdinaryPool input e raw false = .ok bad)
    (denied : preparePathOrNeeded a opts path input bad = .error err)
    (made : moveOrdinaryPool input e raw true = .ok out)
    (approved : preparePathOrNeeded a opts path input out = .ok write) :
    specifies (movedPublication? a opts path input e raw) (some (.ok write)) := by
  apply (specifies_iff ..).2
  simp [movedPublication?,ForIn.forIn,prior,denied,made,approved,Id.run,pure,bind]

theorem bothDenied
    (first : moveOrdinaryPool input e raw false = .ok x)
    (denyFirst : preparePathOrNeeded a opts path input x = .error earlier)
    (second : moveOrdinaryPool input e raw true = .ok y)
    (denySecond : preparePathOrNeeded a opts path input y = .error later) :
    specifies (movedPublication? a opts path input e raw) (some (.error earlier)) := by
  apply (specifies_iff ..).2
  simp [movedPublication?,ForIn.forIn,first,denyFirst,second,denySecond,Id.run,pure,bind]

theorem noMove
    (first : moveOrdinaryPool input e raw false = .error earlier)
    (second : moveOrdinaryPool input e raw true = .error later) :
    specifies (movedPublication? a opts path input e raw) none := by
  apply (specifies_iff ..).2
  simp [movedPublication?,ForIn.forIn,first,second,Id.run,pure,bind]
end Logical
