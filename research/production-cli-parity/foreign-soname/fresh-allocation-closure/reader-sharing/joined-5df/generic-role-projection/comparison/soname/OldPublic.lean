import StoredSonameCommand
import OldLinked
import OldVersion
import OldRelocs
import BaselineAction
namespace Patchelf.Research.StoredSoname.Old
open Patchelf Elf ClassView StoredNeeded CLI Research
structure Prepared (src text : ByteArray) where
  v : View
  read : view src = .ok v
  dso : v.objType = 3
  visible : (StringTable.mk (text.push 0)).lookup 0 = some text
  plan : Plan v src text
  refs : BaselineAction.ActionReadback v src plan.words (sonameRequest · text)
  edit : refs.before.all (fun r => sonameMeaning r == some text) = false
  numeric : Numeric plan
  relocs : retainRuntimeRelocations src (emit src plan.words) = .ok ()

/-- Every test reads the original bytes, the request or the two proposed row assignments. -/
def prepare (src text : ByteArray) : Except String (Prepared src text) := do
  let ⟨v,h⟩ ← marked (view src)
  let ⟨d⟩ ← Soname.demand (v.objType = 3) "expected ET_DYN"
  let ⟨t⟩ ← Soname.demand ((StringTable.mk (text.push 0)).lookup 0 = some text) "embedded NUL"
  let p ← qualify v src text
  let r ← BaselineAction.qualifyRoles v src p.words text h
  let ⟨e⟩ ← Soname.demand (r.before.all (fun row => sonameMeaning row == some text) = false) "identity edit"
  let ⟨n⟩ ← qualifyNumeric p
  let ⟨k⟩ ← Soname.oldQualifyRelocations v src p.words h
  return ⟨v,h,d,t,p,r,e,n,k⟩

structure Versioned (extent : Nat) (src text : ByteArray) extends Prepared src text where
  linked : SonameVerdef.Linked.Result src plan.words
  runtime : SonameVerdef.Runtime.Result extent src plan.words

def prepareVersioned (extent : Nat) (src text : ByteArray) : Except String (Versioned extent src text) := do
  let a ← prepare src text
  let l ← SonameVerdef.Linked.oldQualify src a.v a.plan.words a.read
  let r ← SonameVerdef.Runtime.oldQualify extent src a.v a.plan.words a.read
  return ⟨a,l,r⟩

structure Command (extent : Nat) (src text : ByteArray) extends Versioned extent src text where
  foreign : (src[4]? == some 1 || src[5]? == some 2) = true
  other : SonamePublication.otherMachine src = true
  ss : List Span
  cache : (noRuntimeCache src.size).run src = .ok ((),ss)
  licensed : Licensed src plan.words ss

def prepareCommand (extent : Nat) (src text : ByteArray) : Except String (Command extent src text) := do
  let a ← prepareVersioned extent src text
  let ⟨f⟩ ← Soname.demand ((src[4]? == some 1 || src[5]? == some 2) = true) "expected class-dispatched file"
  let ⟨m⟩ ← Soname.demand (SonamePublication.otherMachine src = true) "source requires MIPS publication"
  let ⟨(_,ss),h⟩ ← marked ((noRuntimeCache src.size).run src)
  let ⟨l⟩ ← Soname.demand (Licensed src a.plan.words ss) "cache bytes changed"
  return ⟨a,f,m,ss,h,l⟩

end Patchelf.Research.StoredSoname.Old
