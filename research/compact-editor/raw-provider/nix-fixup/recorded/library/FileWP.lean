import NixPackage
import WorldWP
open Std.WP Lean.Order
namespace RecordedLibrary
/-- Arbitrary successful and failed postconditions of the genuine command at its original world. -/
theorem fileWP {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)]
    [LawfulMonadLiftT m (StateM σ)] {eligible : ByteArray → m Bool} {state : σ}
    (p : NixFixup.PlanM src eligible state) (file : String) (w env wr next : World)
    (plain : file.startsWith "-" = false) (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr)
    (opened : Recorded.Opened src (Recorded.answerM eligible state p.old (Wheel.selected p.names 1) []).2.2 wr next)
    (post : UInt32 → World → Prop) (err : IO.Error → World → Prop) :
    wp (asState (mainBytes (["--shrink-rpath",file].map String.toUTF8))) post err w =
      wp (asState (NixFixup.fileResultAt file src p.assignment.bytes)) post err next := by
  simp only [WP.wp,WP.trans,asState]
  rw [p.file file w env wr next plain quiet read opened]
#print axioms fileWP
end RecordedLibrary
