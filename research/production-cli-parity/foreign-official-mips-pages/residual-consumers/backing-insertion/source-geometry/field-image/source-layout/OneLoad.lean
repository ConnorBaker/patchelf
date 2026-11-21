import SourceLayout
open Patchelf Elf ClassView
theorem oneLoad (x : Nat) (success : Nat → α) (failure : Array Nat → α) :
    uniqueIndex.match_3 (fun _ => α) #[x] success failure=success x := rfl
