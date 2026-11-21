import PackageCommands
import PublicFile

/-- The outputs are qualified independently on their original ELF inputs. -/
theorem threePackageCommands (names : ClassLiteral.Names text dest file)
    (abiName : name.startsWith "@" = false) (clean : name.contains '�' = false)
    (abi : Patchelf.CLI.flagAbi name = pure code)
    (mips : OsAbiCheck.source m text.toUTF8 force code.encode = .ok mr)
    (i386 : OrdinaryI386.standalone i text force = .ok ir)
    (bare : ModeCommand.verifiedFile s raw force = .ok br) :
    ((∃ out, OsAbiCheck.verifiedFile m text.toUTF8 force code.encode = .ok out ∧
      ∀ order, GroupDispatch.ProcessSpec order text name dest file force m out.val) ∧
      (OrdinaryI386.standalone i text force = .ok ir ∧
        OrdinaryI386.Action i ir.val text dest file force)) ∧
    (ModeCommand.verifiedFile s raw force = .ok br ∧ ModeCommand.FileSpec s raw force br.val) :=
  ⟨packageCommands names abiName clean abi mips i386, bare, br.property⟩

#print axioms threePackageCommands
