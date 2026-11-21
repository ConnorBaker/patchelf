import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded
set_option linter.unusedSimpArgs false
namespace DependencyComparison
private def oldSchedule [BEq α] [BEq β] (a b : Except String α) (cache : Except String γ)
    (payload : Except String Unit) (x y : Except String β) (action : α → α) (names : β → β)
    (out : δ) : Except String δ := do
  let old ← a
  need ((← b) == action old) "direct dependency readings differ"
  let _ ← cache
  payload
  need ((← y) == names (← x)) "direct dependency changes retained names"
  return out
private def sharedSchedule [BEq α] [BEq β] (a b : Except String α) (cache : Except String γ)
    (payload : Except String Unit) (x y : Except String β) (action : α → α) (names : β → β)
    (out : δ) : Except String δ := do
  let _ ← cache
  need ((← b) == action (← a)) "ordered dependency roles differ"
  payload
  let before ← x
  need ((← y) == names before) "interleaved dynamic strings differ"
  return out
private theorem order [BEq α] [BEq β] (a b : Except String α) (cache : Except String γ)
    (payload : Except String Unit) (x y : Except String β) (action : α → α) (names : β → β)
    (out : δ) : (oldSchedule a b cache payload x y action names out).toOption =
    (sharedSchedule a b cache payload x y action names out).toOption := by
  cases a <;> cases b <;> (try rename_i av bv; cases ba : bv == action av) <;>
    cases x <;> cases y <;> (try rename_i xv yv; cases bn : yv == names xv) <;>
    cases cache <;> cases payload <;>
    simp_all [oldSchedule,sharedSchedule,need,bind,Except.bind,pure,Except.pure,throwThe,throw,MonadExceptOf.throw,Except.toOption]
def oldDirect (src : ByteArray) (libs : List ByteArray) : Except String ByteArray := do
  let p ← DirectRemoval.plan src libs
  let out := p.out
  let before ← OrderedAdd.dependencyReadings src p.cursor
  ClassView.need ((← OrderedAdd.dependencyReadings out p.cursor) ==
    before.map (OrderedAdd.DependencyEdit.request [] libs []).apply) "direct dependency readings differ"
  let _ ← (StoredNeeded.noRuntimeCache out.size).run out
  keepDependencyPayloads src out
  ClassView.need ((← (← ClassView.view out).stringRoles out ClassView.pathStringTag) ==
    (← (← ClassView.view src).stringRoles src ClassView.pathStringTag).map
      (ClassView.keptDynamicStrings libs false)) "direct dependency changes retained names"
  return out

open ClassView in
def oldGroup (src out : ByteArray) (q : Span) (a : FlagArgs)
    (e : OrderedAdd.DependencyEdit) : Except String Unit := do
  need ((← OrderedAdd.dependencyReadings out q) == (← OrderedAdd.dependencyReadings src q).map e.apply)
    "ordered dependency roles differ"
  keepDependencyPayloads src out
  let before ← (← view src).stringRoles src pathStringTag
  let wanted := before.map fun rs => addedDynamicStrings (a.byteStrings "--add-needed") <|
    (keptDynamicStrings (a.byteStrings "--remove-needed") false rs).map fun (tag,n) =>
      (tag,if tag == 1 then StoredNeeded.rename a.replacements n else n)
  need ((← (← view out).stringRoles out pathStringTag) == wanted) "interleaved dynamic strings differ"
  if !a.replacements.isEmpty then
    let some s ← MappedRequirements.elect src | throw "missing original version roles"
    let some t ← MappedRequirements.elect out | throw "missing resulting version roles"
    need (MappedRequirements.rolesMeaning s.view.format s.roles a.replacements ==
      MappedRequirements.rolesMeaning t.view.format t.roles []) "dependency version meaning differs"
    let (old,aux) ← StoredNeeded.interpret src
    let (fresh,newAux) ← StoredNeeded.interpret out
    let renamed := old.map (StoredNeeded.action a.replacements)
    let allSites := (a.byteStrings "--add-needed").isEmpty && (a.byteStrings "--remove-needed").isEmpty
    need (aux == newAux && (if allSites then fresh == renamed else fresh.filter Prod.fst == renamed.filter Prod.fst))
      "declared version requirements differ"
    NeededReplacement.retainForeignOperands src out

theorem grouped (src out : ByteArray) (q : Span) (a : FlagArgs) (e : DependencyEdit) :
    checkDependencyRequest src out q a e = oldGroup src out q a e := by
  unfold checkDependencyRequest oldGroup checkDependencyRoles keepDependencyRoles
  dsimp only
  simp only [bind_assoc,pure_bind]
  rfl
set_option smartUnfolding false in
set_option maxHeartbeats 1400000 in
theorem direct (src : ByteArray) (libs : List ByteArray) :
    (directDependencyRewrite src libs).toOption = (oldDirect src libs).toOption := by
  unfold directDependencyRewrite oldDirect
  cases hp : DirectRemoval.plan src libs with
  | error why => simp only [bind,Except.bind]
  | ok p =>
    let tagRead : ByteArray → Except String (List StringRefs) := fun b => do let v ← ClassView.view b; v.stringRoles b pathStringTag
    have h := order (dependencyReadings src p.cursor) (dependencyReadings p.out p.cursor)
      ((noRuntimeCache p.out.size).run p.out) (keepDependencyPayloads src p.out)
      (tagRead src) (tagRead p.out) (List.map (DependencyEdit.request [] libs []).apply)
      (List.map (keptDynamicStrings libs false)) p.out
    simpa only [tagRead,oldSchedule,sharedSchedule,bind_assoc,pure_bind,
      checkDependencyRoles, keepDependencyRoles] using h.symm
end DependencyComparison
#print axioms DependencyComparison.grouped
#print axioms DependencyComparison.direct
