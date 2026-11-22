import BarePublication
open Patchelf Elf CLI
namespace EnrolledFile
attribute [local irreducible] registeredReplacementFile
theorem selected (a : FlagArgs) (opts : Options) (path : System.FilePath) (id : ClassView.ObjectId) (ids)
    (w z : Void IO.RealWorld) (read : IO.FS.readBinFile path w = .ok src z) :
    flagFile a opts path [] (id::ids) w = registeredReplacementFile a opts path src (id::ids) z := by
  conv => lhs; whnf; arg 2; change IO.FS.readBinFile path w; rw [read]
  conv => lhs; whnf
  cases registeredReplacementFile a opts path src (id::ids) z <;> rfl
end EnrolledFile
