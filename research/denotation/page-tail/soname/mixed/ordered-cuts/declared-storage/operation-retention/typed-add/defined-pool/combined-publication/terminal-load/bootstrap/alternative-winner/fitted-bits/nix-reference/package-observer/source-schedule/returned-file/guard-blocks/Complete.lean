import Cps
open Patchelf Elf CLI
namespace Patchelf.CLI
private theorem ifb {c : Prop} [Decidable c] {x y : Except String α} (f : α → Except String β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by split <;> rfl
private theorem thb (why : String) (k : α → Except String β) :
    ((throw why : Except String α) >>= k) = .error why := rfl
local macro "commuteCase " n:ident fn:ident "(" t:term "," l:term "," r:term ")" : command =>
  `(theorem $n {α β : Type} (v : $t) (left : $l → Except String α) (right : $r → Except String α) (k : α → Except String β) :
      $fn (fun _ => Except String α) v left right >>= k =
      $fn (fun _ => Except String β) v (fun x => left x >>= k) (fun y => right y >>= k) := by
    cases v <;> first | rfl | (rename_i x; cases x <;> rfl))
commuteCase push0 checkPathRolesK.match_1 (RemovalEvidence, ClassView.PathNameSource, RemovalEvidence)
commuteCase push1 checkPathRolesK.match_22 (Option ByteArray, ByteArray, Option ByteArray)
commuteCase push2 checkPathRolesK.match_19 (PathOccurrences.Evidence, Unit, PathOccurrences.Evidence)
commuteCase push3 checkPathRolesK.match_16 (PathOccurrences.Evidence, Unit, PathOccurrences.Evidence)
commuteCase push4 checkPathRolesK.match_13 (PathOccurrences.Evidence, ClassView.PathNameSource, PathOccurrences.Evidence)
commuteCase push5 checkPathRolesK.match_11 (Option ClassView.PathNameSource, ClassView.PathNameSource, Option ClassView.PathNameSource)
commuteCase push6 checkPathRolesK.match_7 (Option ElfFile, ElfFile, Option ElfFile)
commuteCase push7 checkPathRolesK.match_5 (Option ReachedSet, ReachedSet, Unit)
commuteCase push8 checkPublishedRolesK.match_1 (Option (List (Array (Nat × ByteArray))), List (Array (Nat × ByteArray)), Option (List (Array (Nat × ByteArray))))
private theorem errb (e : String) (k : α → Except String β) : (Except.error e >>= k) = .error e := rfl
macro "norm_bind" : tactic => `(tactic| simp only [ifb,bind_assoc,pure_bind,thb,errb,push0,push1,push2,push3,push4,push5,push6,push7,push8])
theorem commute0 (a : FlagArgs) (opts : Options) (input out : ByteArray)
    (reached : Option ReachedSet) {α : Type} (k : Unit → Except String α) : checkPathRolesK a opts input out reached k = checkPathRoles a opts input out reached >>= k := by
  change checkPathRolesK a opts input out reached k = checkPathRolesK a opts input out reached pure >>= k
  unfold checkPathRolesK
  norm_bind
theorem commute1 (a : FlagArgs) (opts : Options) (input placed out : ByteArray)
    (roleGoal : Option (List (Array (Nat × ByteArray)))) (enrolled : Nat → Bool)
    (demands : ClassView.InitialLoadTail.Demand) {α : Type} (k : Unit → Except String α) : checkPublishedRolesK a opts input placed out roleGoal enrolled demands k = checkPublishedRoles a opts input placed out roleGoal enrolled demands >>= k := by
  change checkPublishedRolesK a opts input placed out roleGoal enrolled demands k = checkPublishedRolesK a opts input placed out roleGoal enrolled demands pure >>= k
  unfold checkPublishedRolesK
  norm_bind
theorem flagBytes_all (a : FlagArgs) (opts : Options)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none)
    (enrolled := ClassView.stringRefTag) (reached : Option ReachedSet := none) : priorFlagBytes a opts input out roleGoal enrolled reached = flagBytes a opts input out roleGoal enrolled reached := by
  rw [atCps a opts input out roleGoal enrolled reached]
  unfold cps flagBytes
  simp only [commute0,commute1,pure_bind] <;> rfl
end Patchelf.CLI
#print axioms Patchelf.CLI.flagBytes_all
