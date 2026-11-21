import ProjectChangedFile
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace ProviderSource
abbrev rawAction := renameProviderRefs
abbrev observeRows (b : ByteArray) := do providerRows b (← view b)
abbrev pathGoal (text : ByteArray) (ps : List Names) (before : List MixedStorage.Part) :=
  before.map fun rows => (observePathRole (renameProviderRefs ps rows)).setPath 29
    (some ((StringTable.findNullFrom text 0 0).getD text)) text.isEmpty
def goal (path : Option ByteArray) (ps : List Names) (before fresh : List MixedStorage.Part) : Bool :=
  match path with
  | none => fresh == before.map (rawAction ps)
  | some text => fresh.map observePathRole == pathGoal text ps before
def callback (src out : ByteArray) (path : Option ByteArray) (old : List MixedStorage.Part) (ps : List Names) : Except String Unit :=
  match path with
  | none => do
    let after ← if out == src then pure old else providerRows out (← view out)
    need (after == old.map (rawAction ps)) "replacement changes retained dynamic strings"
  | some text => do
    let after ← providerRows out (← view out)
    need (after.map observePathRole == pathGoal text ps old) "published dynamic strings differ from their role requests"
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem callback_ok (hs : observeRows src = .ok old) (ht : observeRows out = .ok fresh)
    (h : goal path ps old fresh = true) : callback src out path old ps = .ok () := by
  cases path with
  | some text =>
    change (fresh.map observePathRole == pathGoal text ps old)=true at h
    cases v : view out with
    | error e => simp [observeRows,v,bind,Except.bind] at ht
    | ok u =>
      simp only [observeRows,v,bind,Except.bind] at ht
      simp [callback,v,ht,h,need,bind,Except.bind,pure,Except.pure]
  | none =>
    change (fresh == old.map (rawAction ps))=true at h
    by_cases same : (out == src) = true
    · have eq := eq_of_beq same
      rw [eq,hs] at ht; cases ht
      simp [callback,same,h,need,bind,Except.bind,pure,Except.pure]
    · cases v : view out with
      | error e => simp [observeRows,v,bind,Except.bind] at ht
      | ok u =>
        simp only [observeRows,v,bind,Except.bind] at ht
        simp [callback,same,v,ht,h,need,bind,Except.bind,pure,Except.pure]
end ProviderSource
