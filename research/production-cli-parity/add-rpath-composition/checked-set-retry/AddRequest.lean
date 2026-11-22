import Patchelf.CLI.Flags

namespace Patchelf.CLI
open Patchelf.Elf
/-- The alternate's actual flag operand is determined by both successful
    typed source reads, in precisely the last-RUNPATH/last-RPATH order. -/
theorem addPathSet_operand (a : FlagArgs) (input : ByteArray) (e : ElfFile)
    (component : ByteArray) (key : String)
    (one : a.values.filter (fun kv => kv.1 == "--add-rpath") = [(key,.inr component)])
    (rp run : List ByteArray)
    (hr : Run.dynStrings e .runpath = .ok run) (hp : Run.dynStrings e .rpath = .ok rp)
    (set : FlagArgs) (ok : addPathSet? a input e = some set) :
    set.pathValue "--set-rpath" = some (appendPathComponent ((run.getLast? <|> rp.getLast?).getD {}) component) := by
  simp only [addPathSet?, one, hr, hp] at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Except.toOption, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, _, rfl, _, rfl, roles, _, h⟩ := ok
  cases roles with
  | none => change (none : Option FlagArgs) = some set at h; cases h
  | some roles =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl

theorem addPathSet_fromOriginal (a : FlagArgs) (input : ByteArray) (e : ElfFile)
    (key : String) (component : ByteArray) (rp run : List ByteArray) (roles : ClassView.PathNameSource)
    (one : a.values.filter (fun kv => kv.1 == "--add-rpath") = [(key,.inr component)])
    (noSet : a.pathValue "--set-rpath" = none)
    (pureSet : ({a with values := ("--set-rpath",.inr component) :: a.values.filter (fun kv => kv.1 != "--add-rpath")}).ordinaryPathSet = true)
    (hr : Run.dynStrings e .runpath = .ok run) (hp : Run.dynStrings e .rpath = .ok rp)
    (enroll : ClassView.pathNameSource input = .ok (some roles))
    (old := run.getLast? <|> rp.getLast?) (ho : old = (run.getLast? <|> rp.getLast?) := by rfl)
    (agrees := fun (r : ClassView.PathNameRole) =>
      (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some)
    (ha : agrees = (fun r => (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some) := by rfl)
    (read : (!roles.linked.isEmpty && !roles.worlds.isEmpty && roles.linked.all agrees &&
      roles.worlds.all (fun (_,rs) => !rs.isEmpty && rs.all agrees)) = true) :
    addPathSet? a input e = some {a with values := ("--set-rpath",.inr (appendPathComponent (old.getD {}) component)) :: a.values.filter (fun kv => kv.1 != "--add-rpath")} := by
  subst agrees old
  simp [addPathSet?,one,noSet,pureSet,hr,hp,enroll,Except.toOption,guard]
  split
  · rfl
  · rename_i h
    exact False.elim (h (by simpa using read))
end Patchelf.CLI
