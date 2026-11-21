import GroupMain
import Standalone

open Patchelf.Elf

/-- One literal filename/text condition suffices in both original-source command theorems. -/
theorem packageCommands (names : ClassLiteral.Names text dest file)
    (abiName : name.startsWith "@" = false) (clean : name.contains '�' = false)
    (abi : Patchelf.CLI.flagAbi name = pure code)
    (mips : OsAbiCheck.source m text.toUTF8 force code.encode = .ok mr)
    (i386 : OrdinaryI386.standalone i text force = .ok ir) :
    (∃ out, OsAbiCheck.verifiedFile m text.toUTF8 force code.encode = .ok out ∧
      ∀ order, GroupDispatch.ProcessSpec order text name dest file force m out.val) ∧
    (OrdinaryI386.standalone i text force = .ok ir ∧
      OrdinaryI386.Action i ir.val text dest file force) :=
  ⟨GroupDispatch.source_main names abiName clean abi mips, i386, ir.property.action names⟩

#print axioms packageCommands
