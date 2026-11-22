import Patchelf.CLI.Flags

namespace Patchelf.CLI
open Patchelf.Elf

/-- Source election covers both uniform predecessors and independently read disagreements. -/
theorem addPathRequest_fromOriginal (a : FlagArgs) (input : ByteArray) (e : ElfFile)
    (key : String) (component : ByteArray) (rp run : List ByteArray) (s : ClassView.PathNameSource)
    (one : a.values.filter (fun kv => kv.1 == "--add-rpath") = [(key,.inr component)])
    (noSet : a.pathValue "--set-rpath" = none)
    (pureSet : ({a with values := ("--set-rpath",.inr component) :: a.values.filter (fun kv => kv.1 != "--add-rpath")}).ordinaryPathSet = true)
    (hr : Run.dynStrings e .runpath = .ok run) (hp : Run.dynStrings e .rpath = .ok rp)
    (enroll : ClassView.pathNameSource input = .ok (some s))
    (read : (!s.linked.isEmpty && !s.worlds.isEmpty && s.worlds.all (fun (_,rs) => !rs.isEmpty)) = true) :
    let old := run.getLast? <|> rp.getLast?
    let component' := appendPathComponent (old.getD {}) component
    let agrees := fun (r : ClassView.PathNameRole) =>
      (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some
    addPathRequest? a input e = some
      (if s.linked.all agrees && s.worlds.all (fun (_,rs) => rs.all agrees) then
        .uniform {a with values := ("--set-rpath",.inr component') :: a.values.filter (fun kv => kv.1 != "--add-rpath")}
      else .perRole s component component') := by
  dsimp only
  simp [addPathRequest?,one,noSet,pureSet,hr,hp,enroll,Except.toOption,read,guard]
  split <;> rfl

/-- Even without supplying the original-role witness, every uniform fallback passes
the exact named ADD operand. -/
theorem addPathRequest_operand (a : FlagArgs) (input : ByteArray) (e : ElfFile)
    (component : ByteArray) (key : String)
    (one : a.values.filter (fun kv => kv.1 == "--add-rpath") = [(key,.inr component)])
    (rp run : List ByteArray)
    (hr : Run.dynStrings e .runpath = .ok run) (hp : Run.dynStrings e .rpath = .ok rp)
    (set : FlagArgs) (ok : addPathRequest? a input e = some (.uniform set)) :
    set.pathValue "--set-rpath" = some (appendPathComponent ((run.getLast? <|> rp.getLast?).getD {}) component) := by
  simp only [addPathRequest?, one, hr, hp] at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Except.toOption, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, _, rfl, _, rfl, roles, _, h⟩ := ok
  cases roles with
  | none => cases h
  | some roles =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    rfl

end Patchelf.CLI
