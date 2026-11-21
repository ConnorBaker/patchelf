import Compare
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded
namespace DependencyComparison
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
open ClassView in
def compareDependencyRead [BEq α] (outFirst : Bool) (read : ByteArray → Except String α)
    (src out : ByteArray) (wanted : α → α) (why : String) : Except String Unit :=
  if outFirst then do let after ← read out; need (after == wanted (← read src)) why
  else do let before ← read src; need ((← read out) == wanted before) why

open ClassView in
def exactKeepRoles (direct : Bool) (src out : ByteArray) (names : StringRefs → StringRefs) : Except String Unit := do
  keepDependencyPayloads src out
  compareDependencyRead direct (fun b => do (← view b).stringRoles b pathStringTag) src out (List.map names)
    (if direct then "direct dependency changes retained names" else "interleaved dynamic strings differ")

open ClassView in
def exactCheckRoles (direct : Bool) (src out : ByteArray) (q : Span) (e : OrderedAdd.DependencyEdit)
    (names : StringRefs → StringRefs) : Except String Unit := do
  compareDependencyRead (!direct) (fun b => OrderedAdd.dependencyReadings b q) src out (List.map e.apply)
    (if direct then "direct dependency readings differ" else "ordered dependency roles differ")
  if direct then
    let _ ← (StoredNeeded.noRuntimeCache out.size).run out
  exactKeepRoles direct src out names

def exactDirect (src : ByteArray) (libs : List ByteArray) : Except String ByteArray := do
  let p ← DirectRemoval.plan src libs
  exactCheckRoles true src p.out p.cursor (.request [] libs []) (ClassView.keptDynamicStrings libs false)
  return p.out

open ClassView in
def exactGroup (src out : ByteArray) (q : Span) (a : FlagArgs)
    (e : OrderedAdd.DependencyEdit) : Except String Unit := do
  exactCheckRoles false src out q e fun rs => addedDynamicStrings (a.byteStrings "--add-needed") <|
    (keptDynamicStrings (a.byteStrings "--remove-needed") false rs).map fun (tag,n) =>
      (tag,if tag == 1 then StoredNeeded.rename a.replacements n else n)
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


theorem exactD (s : ByteArray) (ls : List ByteArray) : exactDirect s ls = oldDirect s ls := by
  unfold exactDirect oldDirect exactCheckRoles exactKeepRoles compareDependencyRead
  dsimp only
  simp only [Bool.not_true,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,bind_assoc,pure_bind]
theorem exactG (s b : ByteArray) (q : Span) (a : FlagArgs) (e : DependencyEdit) :
    exactGroup s b q a e = oldGroup s b q a e := by
  unfold exactGroup oldGroup exactCheckRoles exactKeepRoles compareDependencyRead
  dsimp only
  simp only [Bool.not_false,Bool.false_eq_true,ite_true,ite_false,bind_assoc,pure_bind]
  rfl
end DependencyComparison
#print axioms DependencyComparison.exactD
#print axioms DependencyComparison.exactG
