import OrderPhase
import OrderMain
import ModeLiteralRun
import AbiLiteralChars
open Patchelf Elf ClassView StoredNeeded CLI ModeCommand.Literal
namespace GroupDispatch

theorem main_file (n : Names text dest file) (plain : name.startsWith "@" = false)
    (clean : name.contains '�' = false) (parse : flagAbi name = pure abi)
    (r : OsAbiCheck.Result src text.toUTF8 force abi.encode) (pathFirst : Bool) :
    let a := ordered pathFirst text.toUTF8 name dest force #[file]
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ dbg, flagFile a (opts dest force dbg) ⟨file⟩ = (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
      _root_.main (command pathFirst text name dest file force) = runOne file (fun dbg bytes =>
        if bytes = src then ModeCommand.output dest (emit (src.set! 7 abi.encode) r.p.source.ws)
        else next dbg bytes) := by
  exact mainAction n plain clean pathFirst force src _
    (fun dbg _ _ read => handler r dest file name parse pathFirst dbg _ _ read)


def ProcessSpec (pathFirst : Bool) (text name dest file : String) (force : Bool)
    (src out : ByteArray) : Prop :=
  let a := ordered pathFirst text.toUTF8 name dest force #[file]
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile a (opts dest force dbg) ⟨file⟩ = (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    _root_.main (command pathFirst text name dest file force) = runOne file (fun dbg bytes =>
      if bytes = src then ModeCommand.output dest out else next dbg bytes)

/-- An original-source admission yields the verified bytes and both actual process actions. -/
theorem source_main (n : Names text dest file) (plain : name.startsWith "@" = false)
    (clean : name.contains '�' = false) (parse : flagAbi name = pure abi)
    (accepted : OsAbiCheck.source src text.toUTF8 force abi.encode = .ok r) :
    ∃ out, OsAbiCheck.verifiedFile src text.toUTF8 force abi.encode = .ok out ∧
      ∀ order, ProcessSpec order text name dest file force src out.val := by
  unfold OsAbiCheck.verifiedFile
  simp only [accepted, bind, Except.bind, pure, Except.pure]
  exact ⟨_,rfl,fun order => main_file n plain clean parse r order⟩

/-- Literal process spellings verified here. These reuse the actual ABI converter lemmas. -/
theorem linux_sysv (linux : Bool) (n : Names text dest file)
    {r : OsAbiCheck.Result src text.toUTF8 force (if linux then 3 else 0)}
    (accepted : OsAbiCheck.source src text.toUTF8 force (if linux then 3 else 0) = .ok r) :
    ∃ out, OsAbiCheck.verifiedFile src text.toUTF8 force (if linux then 3 else 0) = .ok out ∧
      ∀ order, ProcessSpec order text (if linux then "Linux" else "SYSV") dest file force src out.val := by
  cases linux
  · exact source_main n sysvChars.1 sysvChars.2 sysv accepted
  · exact source_main n linuxChars.1 linuxChars.2 GroupDispatch.linux accepted

end GroupDispatch
#print axioms GroupDispatch.source_main
