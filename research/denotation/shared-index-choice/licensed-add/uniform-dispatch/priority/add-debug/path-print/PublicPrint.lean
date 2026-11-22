import Patchelf.CLI.Flags
open Patchelf CLI Elf
namespace PrintThenEdit

theorem ordinary (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (watch : List ClassView.Span) (off : a.printsBeforePathEdit = false) :
    flagFile a opts path watch = (do
      let input ← IO.FS.readBinFile path
      applyFlagBytes a opts path watch input) := by
  simp only [flagFile, off, Bool.false_eq_true, ↓reduceIte]

theorem observeThenEdit (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (watch : List ClassView.Span) (on : a.printsBeforePathEdit = true) :
    flagFile a opts path watch = (do
      let input ← IO.FS.readBinFile path
      printPathBytes input
      applyFlagBytes {a with flags := a.flags.filter (· != "--print-rpath")} opts path watch input) := by
  simp only [flagFile, on, ↓reduceIte]

theorem unprinted (a : FlagArgs) (h : a.has "--print-rpath" = false) :
    a.printsBeforePathEdit = false := by simp [FlagArgs.printsBeforePathEdit, h]

end PrintThenEdit
