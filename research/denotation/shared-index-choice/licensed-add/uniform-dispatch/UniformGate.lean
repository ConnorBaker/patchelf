import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
namespace UniformAdd

/-- A real version-definition source remains on its former dispatch for any ADD spelling. -/
theorem rejectedDefinitions (a : FlagArgs) (src : ByteArray) (s : PathNameSource)
    (elect : pathNameSource src = .ok (some s)) (defs : appendNoDefs s = false) :
    coupledAdd? a src = none := by
  unfold coupledAdd?
  cases a.pathValue "--add-rpath" with
  | none => rfl
  | some text =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    unfold guard
    split
    · simp only [pure, Option.bind_some]
      cases h : (parse src).toOption with
      | none => rfl
      | some pe =>
        simp only [Option.bind_some]
        cases req : addPathRequest? a src pe.elf with
        | none => rfl
        | some how => cases how <;> simp [elect,Except.toOption,defs]
    · rfl

end UniformAdd
#print axioms UniformAdd.rejectedDefinitions
