import PackageWatch
open Patchelf.Elf Patchelf.CLI
namespace PackageDecision
abbrev Result := Except String (Except String (ByteArray × ByteArray))
def attempt (a : FlagArgs) (opts : Options) (src candidate : ByteArray)
    (check : ByteArray → Except String Unit) : Result := do
  let proposal ← cachePathBytes a src candidate (fun _ => .error "")
  let final ← checkedPathBytes a opts src proposal none
  return (check final).map fun _ => (proposal, final)

def permissions : Result → List (ByteArray × ByteArray)
  | .ok (.ok pair) => [pair]
  | _ => []

theorem count (r : Result) : (permissions r).length ≤ 1 := by
  cases r with
  | error => simp [permissions]
  | ok s => cases s <;> simp [permissions]

end PackageDecision
