import Patchelf.Main
import Argv
import NativeSetDash
open Patchelf CLI
namespace BareRunpath

theorem mainSelects (word dest : String) :
    main (argv word dest) = runFlags (argv word dest) true := by
  simp only [argv,main,Research.NativeSetIngress.literal_dash,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,if_false]
  rfl
end BareRunpath
