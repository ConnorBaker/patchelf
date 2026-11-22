import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace PreparedChoice
/-- On a successful ordinary move the exact checked commit is selected. -/
theorem firstMove
    (made : moveOrdinaryPool input e raw false = .ok out)
    (approved : preparePathOrNeeded a opts path input out = .ok write) :
    movedPublication? a opts path input e raw = some (.ok write) := by
  simp [movedPublication?,ForIn.forIn,made,approved,Id.run,pure,bind]
/-- Even a produced first file loses if its complete publication guard fails. -/
theorem secondMove
    (prior : moveOrdinaryPool input e raw false = .ok bad)
    (denied : preparePathOrNeeded a opts path input bad = .error err)
    (made : moveOrdinaryPool input e raw true = .ok out)
    (approved : preparePathOrNeeded a opts path input out = .ok write) :
    movedPublication? a opts path input e raw = some (.ok write) := by
  simp [movedPublication?,ForIn.forIn,prior,denied,made,approved,Id.run,pure,bind]

end PreparedChoice
#print axioms PreparedChoice.firstMove
#print axioms PreparedChoice.secondMove
