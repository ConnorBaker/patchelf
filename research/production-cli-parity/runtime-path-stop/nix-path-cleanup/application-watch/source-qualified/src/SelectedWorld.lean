import SelectedElection
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname

structure InputWorld (v : View) (src : ByteArray) (layers : List LoadPages) (ws : Words) (origin : Nat)
    extends Election v src ws layers origin where
  poolAddr : Nat
  poolLen : Nat
  poolSpan : Span
  oldPool : ByteArray
  newPool : ByteArray
  sourceOrigin : v.runtimeOrigin (some layers) src poolAddr poolLen = .ok poolSpan
  oldBytes : oldPool = poolSpan.bytes src
  newBytes : newPool = poolSpan.bytes (emit src ws)
  oldRead : v.mappedPool src layers old = .ok (poolAddr,oldPool)
  newRead : v.mappedPool (emit src ws) layers fresh = .ok (poolAddr,newPool)
  sourceStrings : PathStrings
  freshStrings : PathStrings
  oldRefs : pathRoleStrings oldPool old = .ok sourceStrings
  newRefs : pathRoleStrings newPool fresh = .ok freshStrings

def inputWorld (n : Nat) (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (origin : Nat) :
    Except String (InputWorld v src layers ws origin) := do
  let e ← electRows n v src ws layers origin
  let coord := fun rows tag => dynamicValue rows tag "runtime string-table coordinate" "missing tag"
  let ⟨a,aOld⟩ ← marked (coord e.old 5)
  let ⟨n,nOld⟩ ← marked (coord e.old 10)
  let ⟨a₂,ha₂⟩ ← marked (coord e.fresh 5)
  let ⟨ea⟩ ← demand (a₂ = a) "changed DT_STRTAB"
  have aNew := ha₂.trans (congrArg Except.ok ea)
  let ⟨n₂,hn₂⟩ ← marked (coord e.fresh 10)
  let ⟨en⟩ ← demand (n₂ = n) "changed DT_STRSZ"
  have nNew := hn₂.trans (congrArg Except.ok en)
  let ⟨p,hp⟩ ← marked (v.runtimeOrigin (some layers) src a n)
  let ⟨pool,planned⟩ ← originalSpan src ws p
  let ⟨before,old⟩ ← marked (pathRoleStrings (p.bytes src) e.old)
  let ⟨after,fresh⟩ ← marked (pathRoleStrings pool e.fresh)
  have hit := mappedBytes hp
  have future := (mappedBytes ((sameOrigin v src ws ..).trans hp)).trans (congrArg Except.ok planned)
  return ⟨e,a,n,p,p.bytes src,pool,hp,rfl,planned.symm,by
    simp only [coord] at *
    simp [View.mappedPool,aOld,nOld,hit,bind,Except.bind,pure,Except.pure],by
    simp only [coord] at *
    simp [View.mappedPool,aNew,nNew,future,bind,Except.bind,pure,Except.pure],before,after,old,fresh⟩

/-- A single source-elected extent, with both successful actual name readings.
    The empty-table case remains valid even when a zero-width VA has no file origin. -/
structure NamePair (f : Format) (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (addr n : Nat) (a b : ByteArray) where
  oldTable : ByteArray
  newTable : ByteArray
  names : Array (Option ByteArray)
  oldRead : v.runtimeBytes (some layers) src addr n = .ok oldTable
  newRead : v.runtimeBytes (some layers) (emit src ws) addr n = .ok newTable
  oldNames : StoredRunpath.names f oldTable a = .ok names
  newNames : StoredRunpath.names f newTable b = .ok names

def namePair (w : InputWorld v src layers ws origin) (f : Format) (addr n : Nat) :
    Except String (NamePair f v src ws layers addr n w.oldPool w.newPool) := do
  let ⟨t,oldRead⟩ ← marked (v.runtimeBytes (some layers) src addr n)
  let ⟨names,actual⟩ ← marked (StoredRunpath.names f t w.oldPool)
  let ⟨same⟩ ← mappedNames f v src ws layers addr n w.poolAddr w.poolLen
  have oldPool := (mappedBytes w.sourceOrigin).trans (congrArg Except.ok w.oldBytes.symm)
  have newPool := (mappedBytes ((sameOrigin v src ws ..).trans w.sourceOrigin)).trans (congrArg Except.ok w.newBytes.symm)
  if empty : n = 0 then
    have newRead : v.runtimeBytes (some layers) (emit src ws) addr n = .ok t := by
      rw [empty,runtimeEmpty,← empty]; exact oldRead
    return ⟨t,t,names,oldRead,newRead,actual,by
      simp only [oldRead,newRead,oldPool,newPool,bind,Except.bind] at same
      exact same.trans actual⟩
  let ⟨s,hs⟩ ← marked (v.runtimeOrigin (some layers) src addr n)
  let ⟨next,predicted⟩ ← originalSpan src ws s
  have newRead := (mappedBytes ((sameOrigin v src ws ..).trans hs)).trans (congrArg Except.ok predicted)
  return ⟨t,next,names,oldRead,newRead,actual,by
    simp only [oldRead,newRead,oldPool,newPool,bind,Except.bind] at same
    exact same.trans actual⟩

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.inputWorld
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.namePair
