import Site
import ReachedWP
open scoped Patchelf.Research.ReachedWP
open Patchelf.Research.ReachedWP
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace EnrolledBootstrap
attribute [local instance] byteArrayLawfulBEq
def printArgs : FlagArgs := {flags := ["--print-rpath"]}
theorem printPrepared : flagBytes printArgs opts input input = .ok input := by
  simp [flagBytes, printArgs, FlagArgs.bytesValue, FlagArgs.pathValue, FlagArgs.has,
        FlagArgs.editsSearchPath, InitialLoadTail.placeWith, bind, Except.bind, pure, Except.pure]
/-- Normal read-only command preserves its original stdout and filesystem effects,
and applies all selected file consumers even on identity. -/
theorem printFile : flagFile printArgs opts path = (do
    let b ← IO.FS.readBinFile path
    printPathBytes b
    commitPrepared printArgs opts path b (b,none)) := by
  unfold flagFile
  apply congrArg (Bind.bind (IO.FS.readBinFile path))
  funext b
  have guard : (printArgs.has "--print-rpath" && printArgs.flags.all (fun k =>
      ["--print-rpath","--debug","--no-sort","--force-rpath","--no-clobber-old-sections"].contains k) &&
      printArgs.values.all (fun (k,_) => ["--output","--page-size","--allowed-rpath-prefixes"].contains k) &&
      printArgs.replacements.isEmpty && printArgs.renames.isEmpty) = true := by decide
  rw [if_pos guard]
  simp only [publishFlagFile,printPrepared,IO.ofExcept,pure_bind,bind_pure]
/-- Instantiation of the existing exact-state WP bind rule at its own next result. -/
theorem openedBind (m : IO α) (k : α → IO β) (opened : m w = .ok x w') :
    (m >>= k) w = k x w' :=
  (exact_iff _ _ _).mp ((bind_at m k opened _).mpr rfl)
/-- A source-only sufficient condition for the exact normal read-only action.
An admitted original's file and first stdout action complete in the assumed worlds. -/
theorem printAdmitted (opened : IO.FS.readBinFile path w₀ = .ok src w₁)
    (printed : printPathBytes src w₁ = .ok () w₂)
    (read : bootstrapReading site src = .ok (frame,rows))
    (ok : BootstrapPath.Allows rows) :
    flagFile printArgs {consumers := [site.consumer]} path w₀ = .ok () w₂ := by
  rw [printFile]
  have first := openedBind (IO.FS.readBinFile path)
    (fun b => do printPathBytes b; commitPrepared printArgs {consumers := [site.consumer]} path b (b,none)) opened
  refine first.trans ?_
  have second := openedBind (printPathBytes src)
    (fun _ => commitPrepared printArgs {consumers := [site.consumer]} path src (src,none)) printed
  refine second.trans ?_
  have accepted := (retain (name := "bootstrap code or entry") (bootstrapPath site)).mpr
    ⟨frame,(elected read).mpr ok,(elected read).mpr ok⟩
  have committed := identity (opts := {consumers := [site.consumer]}) (a := printArgs)
    (src := src) (dest := path) (by simpa [BootstrapSite.consumer] using accepted) rfl
  rw [committed]
  rfl
end EnrolledBootstrap
#print axioms EnrolledBootstrap.printPrepared
#print axioms EnrolledBootstrap.printFile
#print axioms EnrolledBootstrap.printAdmitted
#print axioms EnrolledBootstrap.openedBind
