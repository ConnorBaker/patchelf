import PackageDecision
open Patchelf.Elf Patchelf.CLI
namespace PackageDecision
theorem direct (a : FlagArgs) (opts : Options) (src candidate : ByteArray)
    (check : ByteArray → Except String Unit) :
    attempt a opts src candidate check =
      (match cachePathBytes a src candidate (fun _ => .error "") with
       | .error hard => .error hard
       | .ok proposal => match checkedPathBytes a opts src proposal none with
         | .error hard => .error hard
         | .ok final => .ok ((check final).map fun _ => (proposal, final))) := by
  unfold attempt
  cases cachePathBytes a src candidate (fun _ => .error "") with
  | error => rfl
  | ok p => simp only [bind, Except.bind]; cases checkedPathBytes a opts src p none <;> rfl
end PackageDecision
#print axioms PackageDecision.direct
