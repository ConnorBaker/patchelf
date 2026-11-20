import ForeignCommand
import Std.Do
#synth Std.Do.WPMonad (Except String) _
#synth Std.Do.WPMonad (EStateM String Nat) _
#check Std.Iter.find?_toList
#check Std.Rco.toList_iter
#check List.range_eq_toList_rco
#print axioms Patchelf.Elf.StoredNeeded.Site.choose_eq_chooseImpl
#print axioms Patchelf.Research.NeededPublic.foreign_public
