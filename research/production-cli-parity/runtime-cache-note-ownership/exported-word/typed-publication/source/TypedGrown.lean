import WatchGrown
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI VersionSupport.MovedPool
namespace Patchelf.Research.FreshPath
private theorem singleChoice {e : ElfFile} {row : DynEntry}
    (pool : requirePathPool src e = .ok ())
    (nonzero : e.dynstr.any (·.bytes.isEmpty) = false)
    (sizeTag : (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0) = false)
    (paths : (e.dynamic.getD #[]).filter (·.isRpathish) = #[row])
    (different : ((e.dynstr.bind (·.lookup row.value.toNat)) == some path) = false)
    (noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false) :
    replacePathRowsBytes opts src e path = runDynChoice (source := some src) opts "setRpath" e
      (fun v _ => realizePathSlot src v opts.forceRpath path (exclusiveSlotAt? src e v row none (some path))) := by
  simp [replacePathRowsBytes,pool,nonzero,sizeTag,paths,different,noDefs,withVersionPath,
    bind,Except.bind,pure,Except.pure]
  split <;> symm <;> assumption

private theorem typedChoice (input : ByteArray) (v : ValidElfFile) (path : ByteArray) (force : Bool) (slot)
    (tooLong : (slot.bind Prod.snd).all (fun (p : MappedPathSet.VersionSlot input) => decide (p.stop < path.size)) = true) :
    realizePathSlot input v force path slot = .inr (replacePathAt v force path (slot.map Prod.fst)) := by
  unfold realizePathSlot
  cases h : slot.bind Prod.snd with
  | none => rfl
  | some p =>
    have lt : p.stop < path.size := by simpa [h] using tooLong
    simp [Nat.not_le_of_gt lt]
structure Growth (src : ByteArray) (text : String) (opts : Options) (q : Span) where
  placed : ElfFile
  parsed : ParsedElf
  input : parse src = .ok parsed
  before : PathStrings
  result : replacePathRowsBytes opts src parsed.elf text.toUTF8 = .ok (.bytes (encodeBody placed))
  linked : ∃ pc dc, Role (encodeBody placed) pc dc before text.toUTF8 opts.forceRpath
  mapped : MappedWire.Paired src (encodeBody placed) before text.toUTF8 opts.forceRpath
  watched : Apps.observe (encodeBody placed) [q] = Apps.observe src [q]
  handler : ∀ st : FlagFileState, st.bytes = src → st.parsed = parsed → st.notes = none →
    flagPathResult opts st text.toUTF8 = .ok (.bytes (encodeBody placed))

def typedGrown (src : ByteArray) (text : String) (opts : Options) (q : Span) :
    Except String (Growth src text opts q) := do
  let ⟨pe,parsed⟩ ← witness (parse src) "original parse"
  let e := pe.elf
  let ⟨v,typed⟩ ← witness (Adapter.ofElfFile e) "original adapter"
  let ⟨dyn,dynamic⟩ ← needSome v.dynamic "original typed DYNAMIC"
  let ⟨physical,table⟩ ← needSome e.dynstr "original dynstr"
  let path := text.toUTF8
  let ⟨_,pool⟩ ← witness (requirePathPool src e) "original owner"
  let ⟨first⟩ ← demand (e.dynstr.any (·.bytes.isEmpty) = false ∧
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0) = false) "first path"
  let rs := (e.dynamic.getD #[]).filter (·.isRpathish)
  let ⟨row,rowAt⟩ ← needSome rs[0]? "no original path"
  let ⟨one⟩ ← demand (rs.size = 1) "multiple paths"
  let ⟨changed⟩ ← demand (((e.dynstr.bind (·.lookup row.value.toNat)) == some path) = false) "same path"
  let targetTag := if opts.forceRpath then DynTag.rpath else .runpath
  let ⟨notMany⟩ ← demand ((decide (rs.size > 1) || rs.any fun r => r.tag != targetTag &&
    (e.dynstr.bind (·.lookup r.value.toNat)).any (fun old => path.size ≤ old.size)) = false) "multi-path dispatch"
  let ⟨noDefs⟩ ← demand (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false) "definition family"
  let ⟨i,di⟩ ← needSome e.dynamicIdx "original DYNAMIC index"
  let ⟨sec,originalSection⟩ ← needSome e.sections[i]? "original DYNAMIC section"
  let ⟨before,old⟩ ← witness (refs physical.bytes (slice src (sec.offset.val,sec.encodedSize))) "original declarations"
  let ⟨clear⟩ ← demand ((sizeOwners src e i sec).isEmpty = true) "DYNAMIC size consumer"
  let slot := exclusiveSlotAt? src e v row none (some path)
  let ⟨long⟩ ← demand ((slot.bind Prod.snd).all (fun p => decide (p.stop < path.size)) = true) "selected direct fitting assignment"
  let edited := Adapter.toElfFile e (replacePathAt v opts.forceRpath path (slot.map Prod.fst))
  let ⟨_,newSec⟩ ← needSome edited.sections[i]? "proposed DYNAMIC section"
  let placed := planned opts.pageSize src e edited (selected opts.pageSize src e edited)
  let ⟨poolOut,poolWin⟩ ← region placed placed.dynstrIdx
  let ⟨dynOut,dynWin⟩ ← region placed placed.dynamicIdx
  let ⟨_numeric⟩ ← demand (placed.dynstrIdx = some dynOut.link.toNat) "wrong proposed sh_link"
  let ⟨after,observed⟩ ← witness (refs poolOut.writeContent dynOut.writeContent) "proposed linked references"
  let ⟨retained⟩ ← demand (after.withoutPaths = before.withoutPaths ∧
    MappedPathSet.paths after = #[(if opts.forceRpath then 15 else 29,some path)]) "proposed linked references differ"
  let ⟨frame⟩ ← watch src placed q
  let ⟨mapped⟩ ← MappedWire.capturePair src placed before path opts.forceRpath
  have result : replacePathRowsBytes opts src e path = .ok (.bytes (encodeBody placed)) := by
    have single : rs = #[row] := by
      apply Array.ext (by simpa using one)
      intro j hj _
      have : j = 0 := by omega
      subst j
      simpa using (getElem?_eq_some_iff.mp rowAt).2
    rw [singleChoice (opts := opts) pool first.1 first.2 single changed noDefs]
    have choice := typedChoice src v path opts.forceRpath slot long
    have keep (raw) : retainsDynamicSizeBytes src raw e edited = true := by
      dsimp [sizeOwners] at clear
      simp only [retainsDynamicSizeBytes,di,originalSection,newSec]
      split <;> simp_all
    have run : runDynChoice opts "setRpath" e
        (fun x _ => realizePathSlot src x opts.forceRpath path (exclusiveSlotAt? src e x row none (some path))) (some src) =
        .ok (.bytes (encodeEditWith opts.pageSize e edited (some src))) := by
      dsimp only [slot] at choice
      simp only [runDynChoice,typed,choice]
      dsimp only [edited,slot] at keep ⊢
      simp [keep]
      split <;> simp_all
    have eq := selected_bytes opts.pageSize src e edited
    exact run.trans (congrArg (fun b => Except.ok (RunResult.bytes b)) eq)
  return ⟨placed,pe,parsed,before,result,by
    exact ⟨(poolOut.offset.val,poolOut.encodedSize),(dynOut.offset.val,dynOut.encodedSize),after,
      by simpa only [slice,poolWin,dynWin] using observed,retained⟩,mapped,frame,by
    intro st bs peeq nt
    simp only [flagPathResult,nt,peeq,bs]
    dsimp only [rs,targetTag,e,path] at notMany
    rw [notMany]
    exact result⟩
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.typedGrown
