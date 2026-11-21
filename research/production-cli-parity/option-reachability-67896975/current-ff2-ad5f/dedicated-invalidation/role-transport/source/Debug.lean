import Patchelf.Elf.MipsRuntime
open Patchelf Elf ClassView
namespace CacheRemoval
abbrev Raw := Array (Nat×Nat)
def index (rs : Raw) := lastTag? (Array.range rs.size) (fun i => rs[i]!.1) 0x70000035
def debug (f : Format) (base : Nat) (a b : Raw) : Except String
    (PLift (mipsDebugWord f base b = mipsDebugWord f base a)) := do
  match h : index a, k : index b with
  | some i,some j =>
    if ok : j≤i ∧ b[j]!.2=(a[i]!.2+(i-j)*f.dynamic.size)%(256^f.word) then
      return ⟨by
        change ((index b).map _).orElse _=((index a).map _).orElse _
        rw [k,h]
        dsimp only [Option.map,Option.orElse]
        rw [ok.2,Nat.add_mod_mod]
        have x : j*f.dynamic.size+(i-j)*f.dynamic.size=i*f.dynamic.size := by
          rw [←Nat.add_mul,Nat.add_sub_of_le ok.1]
        rw [show base+j*f.dynamic.size+(a[i]!.2+(i-j)*f.dynamic.size)=base+i*f.dynamic.size+a[i]!.2 by omega]⟩
    else throw "moved relative slot lacks original displacement"
  | none,none =>
    if eq : lastTag? b Prod.fst 0x70000016=lastTag? a Prod.fst 0x70000016 then
      return ⟨by unfold mipsDebugWord; change ((index b).map _).orElse _=((index a).map _).orElse _; simpa [h,k] using eq⟩
    else throw "original absolute debugger pointer differs"
  | _,_ => throw "relative debugger selector changed"
end CacheRemoval
