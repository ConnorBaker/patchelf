import StepLoopLaw
import FitPlanSource
import LinkedVersionSpans
import ModeResources
import TypedOuter
import OldQualify
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CacheFitImage
private def present (x : Option α) (why : String) : Except String {a // x=some a} :=
  match x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error why

private def okay (why : String) (x : Except ε α) : Except String {a // x=.ok a} :=
  match x with | .ok a => .ok ⟨a,rfl⟩ | .error _ => .error why

def fitVariant (opts : Options) (src text : ByteArray) (ws : Words) (ok : Licensed src ws []) (e : ElfFile)
    (t : PathNameSource) (fresh : pathNameSource (emit src ws)=.ok (some t)) :
    Except String (OriginalComparison.Source opts (emit src ws) text e) := do
  let ⟨poolOK⟩ ← sourcePathPool src ws e
  let ⟨defs⟩ ← Research.Soname.demand (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF)=false) "unsupported VERDEF"
  let ⟨rows,dr⟩ ← present e.dynamic "no selected DYNAMIC"
  let ⟨pool,po⟩ ← present e.dynstr "no selected string pool"
  let ⟨i,number⟩ ← present ((finalTagIndex rows .runpath).orElse (fun _ => finalTagIndex rows .rpath)) "no path"
  let ⟨row,entry⟩ ← present rows[i]? "missing row"
  let ⟨prior,already⟩ ← present (pool.lookup row.value.toNat) "missing spelling"
  let ⟨diff⟩ ← Research.Soname.demand ((prior == text)=false) "unchanged spelling"
  let ⟨di,idyn⟩ ← present e.dynamicIdx "no dynamic section"
  let ⟨dyn,ds⟩ ← present e.sections[di]? "missing dynamic section"
  let ⟨pi,ip⟩ ← present e.dynstrIdx "no strtab index"
  let ⟨st,ps⟩ ← present e.sections[pi]? "no strtab section"
  let ⟨path⟩ ← Research.Soname.demand (row.isRpathish=true) "inactive path"
  let ⟨v,adapter⟩ ← okay "invalid projected typed model" (Adapter.ofElfFile e)
  let ⟨old,before⟩ ← present (v.dynstr.toTable.lookup row.value.toNat) "missing source path"
  let area : Span := ⟨st.offset.val,st.encodedSize⟩
  let ⟨initial,hi⟩ ← linkedVersionSpans src ws t.view ok
  let ⟨resources,vs⟩ ← versionSpansNew src ws t initial hi
  let ⟨slot,h⟩ ← exactSlot src ws ok t fresh area row.value.toNat old text resources vs
  have good : ∃ b i was, SlotFrom b i was text slot := by
    obtain ⟨z,_,eq⟩ := h
    exact ⟨area,row.value.toNat,old,eq ▸ z.property⟩
  let ⟨facts⟩ ← originalPrograms src ws e
  let ⟨(bounds,chosen),shape⟩ ← present (restFrom src ws slot good e v row pi di st dyn rows old) "typed source ownership conflict"
  let ⟨selected,sel⟩ ← present chosen "typed source chose no version slot"
  have result : exclusiveSlotFrom? (emit src ws) e v row none (some text)=some (bounds,some selected) := by
    obtain ⟨z,hz,eq⟩ := h
    subst slot
    rw [chooseRest ok ip idyn ps ds dr path before facts hz]
    rwa [sel] at shape
  have winner : selected.val=slot := by
    obtain ⟨z,hz,fromObserved⟩ := OriginalComparison.chosenOrigin _ _ e v row st old pi ip ps before result
    obtain ⟨u,hu,fromSource⟩ := h
    have eq : z=u := Except.ok.inj (hz.symm.trans hu)
    exact fromObserved.symm.trans ((congrArg Subtype.val eq).trans fromSource)
  let ⟨fits⟩ ← Research.Soname.demand (text.size ≤ bounds.2-bounds.1) "insufficient selected space"
  let ⟨eqprep⟩ ← prepareOriginal src ws t
  let ⟨prep,hprep⟩ ← marked (prepare src t 29 false)
  let ⟨tabs,ht⟩ ← marked (rootTables t.view src t)
  let mode := (if opts.forceRpath then DynTag.rpath else .runpath).encodeU64.toNat
  let ⟨(words,reads),hm⟩ ← modeResources src ws ok t area slot.span slot.bytes tabs
    (slot.reads ++ (prep.reads++resources)) mode
  let ⟨unchanged⟩ ← Research.Soname.demand (Licensed src ws (words.map Prod.fst)) "changed target fields in erase"
  let ⟨licensed⟩ ← Research.Soname.demand (Licensed src words reads) "conflicting observations"
  return ⟨v,rows,pool,row,i,bounds.1,bounds.2,prior,dyn,st,slot,words,reads,poolOK,defs,dr,po,number,entry,
    already,by simp [idyn,ds],by simp [ip,ps],diff,adapter,by simp [exclusiveSlotAt?,result,winner],
    fits,pi,old,ip,ps,before,by
      have mat := materialsFrom src ws t fresh vs (eqprep.trans hprep) ht
      simp only [OriginalComparison.oldPlan,mat,bind,Except.bind]
      exact hm,secondLicense unchanged licensed⟩
end CacheFitImage
