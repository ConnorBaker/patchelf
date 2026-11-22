import SplitBody
open Patchelf Elf CLI ClassView
namespace BareRunpath

theorem ordinaryError (src raw : ByteArray) (dest file : String) (o : Options) (pe : ParsedElf)
    (action : (flagRunActions (args raw dest file) o false false).run
        (initial (FileTrailer.split src pe.elf).body pe) = throw (IO.userError why)) (v : Void IO.RealWorld) :
    ordinaryPathBody (args raw dest file) o src false pe v = .error (IO.userError why) v := by
  unfold ordinaryPathBody
  simp only [show (args raw dest file).has "--no-clobber-old-sections" = false from rfl,
    show (args raw dest file).bytesValue "--set-soname" = none from rfl,
    show (args raw dest file).ordinaryPathSet = true from rfl,
    Option.isSome_none,Bool.not_true,Bool.not_false,Bool.false_and,Bool.false_or,
    Bool.and_false,Bool.false_eq_true,if_false]
  change EST.bind ((flagRunActions (args raw dest file) o false false).run
    (initial (FileTrailer.split src pe.elf).body pe)) _ v = _
  rw [action]
  rfl
end BareRunpath
