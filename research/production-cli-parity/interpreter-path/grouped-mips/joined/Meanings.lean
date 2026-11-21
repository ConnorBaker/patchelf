import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView

/-- The public MIPS guard compares each actual source page's independently
elected readings with the action applied to that page's own rows. -/
theorem mips_roles_iff {src dst : ByteArray} {v w : View}
    (mips : linuxMips32 src = true) (vs : view src = .ok v) (ws : view dst = .ok w)
    (before : v.mipsRoles src false = .ok old) (after : w.mipsRoles dst false = .ok new)
    (act : Array (Nat × ByteArray) → Array (Nat × ByteArray)) :
    retainMipsRoles src dst (some act) = .ok () ↔
      (old.all fun (page,rs) => (new.lookup page).any fun actual =>
          actual == rs.map fun (word,refs) => (word,act refs)) = true := by
  simp only [retainMipsRoles,mips,vs,ws,Pure.pure,Except.pure,Option.isNone_some,
    Bind.bind,Except.bind,before,after]
  change (need _ _ : Except String Unit) = .ok () ↔ _
  unfold need
  split <;> simp_all <;> rfl
#print axioms mips_roles_iff
