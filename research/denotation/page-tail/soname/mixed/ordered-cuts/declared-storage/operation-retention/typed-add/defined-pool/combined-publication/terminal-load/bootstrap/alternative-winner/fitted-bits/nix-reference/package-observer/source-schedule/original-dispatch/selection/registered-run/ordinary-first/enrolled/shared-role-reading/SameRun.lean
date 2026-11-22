import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace PackageSet.Shared

private instance {v : α} : Subsingleton {x : α // x = v} :=
  ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩

/-- The registration determines the consumer at every file. Sharing changes
    neither branch of file IO, including externally observed errors. -/
theorem command (args proc roster alternative)
    (scope : ∀ p (o : Options), o.consumers = roster p → ByteArray → ReadingScope o) :
    runFlags args proc roster alternative scope = runFlags args proc roster alternative :=
  congrArg (fun x => runFlags args proc roster alternative x) (Subsingleton.elim _ _)

theorem file (args cfg p choose) (scope : ByteArray → ReadingScope cfg) :
    flagFile args cfg p choose scope = flagFile args cfg p choose :=
  congrArg (fun x => flagFile args cfg p choose x) (Subsingleton.elim _ _)

end PackageSet.Shared
#print axioms PackageSet.Shared.command
#print axioms PackageSet.Shared.file
