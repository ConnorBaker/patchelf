import SonameProjection
import CacheProjection
import StringReads
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.Research Soname VerdefPath
open ResolutionCache.Projection
namespace OrdinaryFitting.SourceClass.Names
abbrev Row := Nat × Nat
abbrev Ref := Nat × ByteArray
def change (tag : Nat) (text : ByteArray) (r : Ref) : Ref :=
  if pathTag r.1 then (tag,text) else r

def item (pool : ByteArray) (r : Row) : Except String (Option Ref) :=
  if stringRefTag r.1 then some <$> readRef pool r else pure none

private theorem hit {pool : ByteArray} {r : Row} {name : ByteArray}
    (take : stringRefTag r.1 = true) (seen : (StringTable.mk pool).lookup r.2 = some name) :
    item pool r=.ok (some (r.1,name)) := by
  simp [item,readRef,take,seen]; rfl

def single (src text : ByteArray) (ws : Words) (pool : Span) (pos tag : Nat) (r : Row)
    (plain : StringTable.findNullFrom text 0 0 = none) :
    Except String {o // item (pool.bytes src) r = .ok o ∧
      item (window src ws pool) r=.ok (o.map (change tag text))} := do
  if selected : stringRefTag r.1 then
    let old := pool.bytes src
    let proposed := window src ws pool
    let some ⟨name,seen⟩ := ((StringTable.mk old).lookup r.2).attach | throw "invalid original reference"
    if path : pathTag r.1 then
      let ⟨address⟩ ← demand (r.1=tag ∧ pool.pos+r.2=pos) "independent path cell"
      let ⟨bytes⟩ ← demand (proposed.extract r.2 (r.2+text.size+1)=text.push 0) "missing assigned path bytes"
      have rd := StringTable.lookup_of_stored_bytes proposed text r.2 bytes
      return ⟨some (r.1,name),hit selected seen,by
        have seen' : (StringTable.mk proposed).lookup r.2 = some text := by simpa [plain] using rd
        simpa [change,path,←address.1] using hit selected seen'⟩
    else
      let ⟨bounds⟩ ← demand (r.2+name.size < proposed.size ∧
        ∀ k : Fin (name.size+1), proposed[r.2+k.val]?=old[r.2+k.val]?) "incompatible original CString bytes"
      have rd := lookup_replay seen bounds.1 (fun j lo hi => by
        simpa only [Nat.add_sub_of_le lo] using bounds.2 ⟨j-r.2,by omega⟩)
      return ⟨some (r.1,name),hit selected seen,by simpa [change,path] using hit selected rd⟩
  else return ⟨none,by simp [item,selected]; rfl,by simp [item,selected]; rfl⟩

def walk (src text : ByteArray) (ws : Words) (pool : Span) (pos tag : Nat)
    (plain : StringTable.findNullFrom text 0 0 = none) (rows : List Row) :
    Except String {xs : List Ref // rows.filterMapM (item (pool.bytes src))=.ok xs ∧
      rows.filterMapM (item (window src ws pool))=.ok (xs.map (change tag text))} := do
  match rows with
  | [] => return ⟨[],rfl,rfl⟩
  | r::rs =>
    let ⟨old,h,k⟩ ← single src text ws pool pos tag r plain
    let ⟨tail,ht,kt⟩ ← walk src text ws pool pos tag plain rs
    match old with
    | none => return ⟨tail,by simp [List.filterMapM_cons,h,ht,bind,Except.bind],by simp [List.filterMapM_cons,k,kt,bind,Except.bind]⟩
    | some x => return ⟨x::tail,by simp [List.filterMapM_cons,h,ht,bind,Except.bind] <;> rfl,by simp [List.filterMapM_cons,k,kt,bind,Except.bind] <;> rfl⟩

def refs (src text : ByteArray) (ws : Words) (pool : Span) (pos tag : Nat)
    (plain : StringTable.findNullFrom text 0 0 = none) (rows : Array Row) :
    Except String {xs : Array Ref // refStrings (pool.bytes src) rows = .ok xs ∧
      refStrings (window src ws pool) rows = .ok (xs.map (change tag text))} := by
  cases rows with | mk rs => exact do
   let ⟨xs,h,k⟩ ← walk src text ws pool pos tag plain rs
   return ⟨xs.toArray,by
     change rs.toArray.filterMapM (item (pool.bytes src))=_
     rw [List.filterMapM_toArray,h]; rfl,by
     change rs.toArray.filterMapM (item (window src ws pool))=_
     rw [List.filterMapM_toArray,k]; simp; rfl⟩
end OrdinaryFitting.SourceClass.Names
#print axioms OrdinaryFitting.SourceClass.Names.refs
