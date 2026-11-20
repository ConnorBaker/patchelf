import CrossRead
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open MappedPathSet VersionSupport Fitting

abbrev CheckedFit (clean out text : ByteArray) := {t : PathNameSource // pathNameSource clean = .ok (some t) ∧
      MappedPathSet.check clean t text true out = .ok out ∧ clean ≠ out ∧
      ∃ obj, initialObjectsAt clean t = .ok obj ∧
        ∀ z, pathNameSource out=.ok (some z) → initialObjectsAt out z = .ok obj}

def FullOutput.fit (q : FullOutput src text pe dest files) :
    let clean := emit src q.b.x.val
    Except String (CheckedFit clean (emit clean q.a.f.plan.words) text) := do
  let p := q.a.f.plan
  let clean := emit src q.b.x.val
  let ws := p.words
  let i := p.row.value.toNat
  let n := p.slot.stop
  let ⟨t,read,checked,changed,_⟩ ← ModeChecked.checkedFromPlan clean text true ws
    ⟨p.st.offset.val,p.st.encodedSize⟩ i n
  let ⟨t',read',el⟩ ← election clean text true ws (fun pool => rewritePathRange pool i (i+n) text)
  let ⟨obj,initial,fresh⟩ ← objSource clean ws t'
  return ⟨t,read,checked,changed,by
    obtain rfl := Option.some.inj (Except.ok.inj (read'.symm.trans read))
    obtain ⟨z,rz,v,_,_,_,l,k⟩ := el
    exact ⟨obj,initial,fun z' r => by
      obtain rfl := Option.some.inj (Except.ok.inj (rz.symm.trans r))
      exact fresh _ v l (objectsOfKeys k)⟩⟩
end Patchelf.Elf.ResolutionCache.Phases
