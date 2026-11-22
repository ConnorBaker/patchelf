import AddRoles

namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded
def priorStored (src : ByteArray) (source : PathNameSource) (tag : Nat) (text : ByteArray)
    (presentEmpty : Bool := false) (counted : Option ByteArray := none) : Except String ByteArray := do
  let p ← prepare src source tag true (text.isEmpty && !presentEmpty) (counted := counted)
  let some first := p.sites[0]? | throw "missing path index"
  let some (out,_) ← assignPathIndices p.format src text p.sites first.field first.old
    (fun _ => true) p.fixed p.reads | throw "requested path absent from an elected pool"
  retainRuntimeRelocations src out
  return out
def priorAccept (src : ByteArray) (s t : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String Unit := do
  need (hasRequestRole s text) "no acquired DYNAMIC for requested path"
  need (normalize t.meaning == (if presentEmpty then someMeaning s.meaning text force
    else setMeaning s.meaning text force)) "requested path or retained symbol/string meaning changed"
  need (policies t == policies s) "retained dynamic policy changed"
  retainChanged src out
  PathVersionNeeds.check src s out t


theorem sameStored (src s tag text empty count) :
    stored src s tag text empty count = priorStored src s tag text empty count := by rfl

theorem sameElected (src s t text force out empty) :
    acceptElected src s t text force out empty = priorAccept src s t text force out empty := by rfl

end Patchelf.Elf.ClassView.MappedPathSet

namespace Patchelf.CLI
open Patchelf.Elf
def addPathSet? (a : FlagArgs) (input : ByteArray) (e : ElfFile) : Option FlagArgs := do
  let [(_, .inr component)] := a.values.filter (fun kv => kv.1 == "--add-rpath") | none
  guard ((a.pathValue "--set-rpath").isNone)
  let rest := a.values.filter (fun kv => kv.1 != "--add-rpath")
  let set := fun raw => {a with values := ("--set-rpath", .inr raw) :: rest}
  guard ((set component).ordinaryPathSet)
  let runpath ← (Run.dynStrings e .runpath).toOption
  let rpath ← (Run.dynStrings e .rpath).toOption
  let old := runpath.getLast? <|> rpath.getLast?
  let some source ← (ClassView.pathNameSource input).toOption | none
  let agrees := fun (r : ClassView.PathNameRole) =>
    (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some
  guard (!source.linked.isEmpty && !source.worlds.isEmpty && source.linked.all agrees &&
    source.worlds.all (fun (_,rs) => !rs.isEmpty && rs.all agrees))
  return set (appendPathComponent (old.getD {}) component)


def oldProjection : AddPathRequest → Option FlagArgs
  | .uniform set => some set
  | .perRole .. => none

private theorem allBoth (xs : List α) (p q : α → Bool) :
    xs.all (fun x => p x && q x) = (xs.all p && xs.all q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Bool.and_assoc, Bool.and_left_comm]

private theorem sameGuard (s : ClassView.PathNameSource) (agrees : ClassView.PathNameRole → Bool) :
    (!s.linked.isEmpty && !s.worlds.isEmpty && s.linked.all agrees &&
      s.worlds.all (fun (_, rs) => !rs.isEmpty && rs.all agrees)) =
    ((!s.linked.isEmpty && !s.worlds.isEmpty && s.worlds.all (fun (_, rs) => !rs.isEmpty)) &&
      (s.linked.all agrees && s.worlds.all (fun (_, rs) => rs.all agrees))) := by
  have h := allBoth s.worlds (fun p => !p.2.isEmpty) (fun p => p.2.all agrees)
  simp only []
  rw [h]
  ac_rfl

private theorem projectGuard (present agrees : Bool) (set : FlagArgs) (s : ClassView.PathNameSource)
    (arg named : ByteArray) :
    ((guard (present = true) : Option Unit).bind fun _ =>
      if agrees then some (.uniform set) else some (.perRole s arg named)).bind oldProjection =
    ((guard ((present && agrees) = true) : Option Unit).bind fun _ => some set) := by
  cases present <;> cases agrees <;> rfl

theorem sameUniform (a : FlagArgs) (src : ByteArray) (e : ElfFile) :
    (addPathRequest? a src e).bind oldProjection = addPathSet? a src e := by
  unfold addPathRequest? addPathSet?
  generalize a.values.filter (fun kv => kv.1 == "--add-rpath") = xs
  split
  · simp only [Option.bind_eq_bind,Option.bind_assoc]
    repeat' (apply congrArg; funext x)
    cases x with
    | none => rfl
    | some s =>
      simp only []
      rw [sameGuard]
      apply projectGuard
  · split <;> simp_all


end Patchelf.CLI
