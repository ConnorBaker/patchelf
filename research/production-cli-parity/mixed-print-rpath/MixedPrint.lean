import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
namespace MixedPrint
set_option maxHeartbeats 200000
attribute [local irreducible] ClassView.view ClassView.PrintPath.read flagLine flagAbi
private theorem io_pure_bind (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

theorem reached_read (bytes text : ByteArray)
    (h : ClassView.PrintPath.read bytes = .ok (some text)) :
    printPathBytes bytes = flagLine text := by
  simp only [printPathBytes,h,IO.ofExcept,io_pure_bind]

theorem no_line (bytes : ByteArray)
    (h : ClassView.PrintPath.read bytes = .ok none) :
    printPathBytes bytes = pure () := by
  simp only [printPathBytes,h,IO.ofExcept,io_pure_bind]

def mixedAbi : FlagArgs := {flags := ["--print-rpath"],values := [("--set-os-abi",.inl "linux")]}

/-- Source view, disjoint header byte, and the query on the source-derived
    OSABI stage determine the exact print effect; final view validation remains. -/
theorem mixed_abi (src text : ByteArray) (v : ClassView.View)
    (hv : ClassView.view src = .ok v)
    (habi : flagAbi "linux" = pure (OsAbi.ofByte 3))
    (hold : src[7]! != 3)
    (hcell : !v.pht.overlaps ⟨7,1⟩ && !v.sht.overlaps ⟨7,1⟩ && v.exclusive ⟨7,1⟩)
    (hread : ClassView.PrintPath.read (src.set! 7 3) = .ok (some text)) :
    classActions mixedAbi src = (do
      flagLine text
      let _ ← IO.ofExcept (ClassView.view (src.set! 7 3))
      pure (src.set! 7 3)) := by
  have prints : mixedAbi.has "--print-rpath" = true := by decide
  have nots (k : String) (h : k ≠ "--print-rpath") : mixedAbi.has k = false := by
    simp [mixedAbi,FlagArgs.has,h]
  have value : mixedAbi.value "--set-os-abi" = some "linux" := by rfl
  have interp : mixedAbi.bytesValue "--set-interpreter" = none := by rfl
  have page : mixedAbi.value "--page-size" = none := by rfl
  simp only [classActions,hv,IO.ofExcept,io_pure_bind,
    prints,nots _ (by decide : "--print-interpreter" ≠ "--print-rpath"),
    nots _ (by decide : "--print-os-abi" ≠ "--print-rpath"),
    nots _ (by decide : "--print-soname" ≠ "--print-rpath"),
    nots _ (by decide : "--print-execstack" ≠ "--print-rpath"),
    nots _ (by decide : "--clear-execstack" ≠ "--print-rpath"),
    nots _ (by decide : "--set-execstack" ≠ "--print-rpath"),
    nots _ (by decide : "--print-needed" ≠ "--print-rpath"),
    nots _ (by decide : "--no-default-lib" ≠ "--print-rpath"),
    value,interp,page,Bool.false_eq_true,ite_false,ite_true,
    Bool.false_and,Bool.false_or,habi]
  have encode : (OsAbi.ofByte 3).encode = 3 := rfl
  have flip : (3 : UInt8) != src[7]! := by simpa [bne_iff_ne,ne_comm] using hold
  simp only [encode,flip,hcell,ite_true,reached_read _ _ hread]

#print axioms reached_read
#print axioms no_line
#print axioms mixed_abi
end MixedPrint
