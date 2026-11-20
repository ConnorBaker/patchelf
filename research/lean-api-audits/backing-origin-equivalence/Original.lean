import Backing754
namespace Patchelf.Elf.ClassView
theorem original (v : View) (fs : Nat) (p : Nat → Slot → Nat) (va n : Nat) :
    v.backingWith fs p va n = v.backingWith754 fs p va n := rfl
end Patchelf.Elf.ClassView
