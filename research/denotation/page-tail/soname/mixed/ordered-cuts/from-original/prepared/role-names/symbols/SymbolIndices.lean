import SourceNames
open Patchelf Elf ClassView MappedPathSet I386Image PoolSource
namespace OrdinaryNames
abbrev Vector := Array (Option ByteArray)
def byCount (anchor : Vector) (n : Nat) := (Array.range n).map (fun i => anchor[i]?.join)
private def one (f : Format) (table pool : ByteArray) (i : Nat) : E (Option ByteArray) := do
  let index := f.field table f.symbol (i*f.symbol.size) .name
  if index == 0 then return none
  let some text := (StringTable.mk pool).lookup index | throw "invalid dynamic symbol name"
  return some text
private def columns (anchor : Vector) (f : Format) (table pool : ByteArray) (i : Nat) :
    E (PLift (one f table pool i=.ok (anchor[i]?.join))) := do
  let ix := f.field table f.symbol (i*f.symbol.size) .name
  match hs : anchor[i]? with
  | none => throw "projected symbol ordinal outside original name table"
  | some none =>
    let ⟨h⟩ ← demand (ix=0) "missing zero symbol-name index"
    return ⟨by unfold ix at h; simp [one,h];rfl⟩
  | some (some text) =>
    let ⟨nonzero⟩ ← demand (ix≠0) "nonzero original symbol-name index became zero"
    let ⟨name⟩ ← atIndex pool text ix
    return ⟨by unfold ix at nonzero name; simp [one,nonzero,name];rfl⟩
private def maps (xs : List Nat) (f : Nat → E α) (g : Nat → α)
    (yes : ∀ i, E (PLift (f i=.ok (g i)))) : E (PLift (xs.mapM f=.ok (xs.map g))) := do
  match xs with
  | [] => return ⟨rfl⟩
  | x::rs =>
    let ⟨h⟩ ← yes x
    let ⟨t⟩ ← maps rs f g yes
    return ⟨by simp [List.mapM_cons,h,t,bind,Except.bind];rfl⟩
def checked (anchor : Vector) (f : Format) (table pool : ByteArray) :
    E {ns // StoredRunpath.names f table pool=.ok ns ∧ ns=byCount anchor ns.size} := do
  let n := table.size/f.symbol.size
  let ⟨ok⟩ ← maps (List.range n) (one f table pool) (fun i => anchor[i]?.join) (columns anchor f table pool)
  return ⟨byCount anchor n,by
    unfold StoredRunpath.names
    change (Array.range n).mapM (one f table pool)=_
    simp only [Array.mapM_eq_mapM_toList,Array.toList_range,ok,byCount]; apply congrArg Except.ok; apply Array.toList_inj.mp; simp,by simp [byCount]⟩
end OrdinaryNames
#print axioms OrdinaryNames.checked
