import EditRows
import PoolValidity
open Patchelf Elf OriginalField CLI ClassView
namespace CutValidity

private theorem poolIndex (e : ElfFile) (ds : StringTable) (pool : e.dynstr=some ds) :
    ∃ p, e.dynstrIdx=some p ∧ ∃ hp:p<e.sections.size, e.sections[p].content=.strtab ds := by
  unfold ElfFile.dynstr at pool
  cases p : e.dynstrIdx with
  | none => simp [p,ElfFile.contentAt] at pool
  | some i =>
    simp only [p,ElfFile.contentAt,Option.bind_some] at pool
    by_cases hi : i<e.sections.size
    · simp only [dif_pos hi] at pool
      generalize sh : e.sections[i].content = s at pool
      cases s <;> simp_all
    · simp [hi] at pool

private theorem startZero (ds : StringTable) (raw : ByteArray) (one : 0<ds.bytes.size)
    (zero : ds.bytes[0]?=some 0) : (ds.appendPathBytes raw).toTable.AbiWellFormed := by
  refine ⟨(ds.appendPathBytes raw).wf,Or.inr ?_⟩
  change (((ds.bytes ++ raw).push 0).data)[0]? = some 0
  change ds.bytes.data[0]? = some 0 at zero
  have h : 0 < ds.bytes.data.size := one
  have hp : 0 < (ds.bytes.data ++ raw.data).size := by rw [Array.size_append];omega
  rw [ByteArray.data_push,ByteArray.data_append,Array.getElem?_push_lt hp,Array.getElem_append_left h]
  simpa only [Array.getElem?_eq_getElem h] using zero

theorem typedEdit (e : ElfFile) (src raw : ByteArray) (ds : StringTable) (rows rs : Array DynEntry)
    (i : Nat) (other : Option Nat) (v : e.IsValid) (pool : e.dynstr=some ds)
    (dyn : e.dynamic=some rows) (size : ds.bytes.isEmpty=false)
    (separate : e.dynstrIdx≠some e.header.shstrndx.toNat)
    (active : ∀ h : i<rows.size, (rows[i]'h).tag≠.null)
    (ok : editPathRows src e ds rows i other raw ⟨.runpath,ds.bytes.size.toUInt64⟩=.ok rs) :
    let new := (ds.appendPathBytes raw).toTable
    let t := dynamicTableImage e rs (some new)
    t.IsValid ∧ t.dynstr=some new ∧ t.phdrs=e.phdrs := by
  obtain ⟨p,pick,hp,old⟩ := poolIndex e ds pool
  obtain ⟨d,idx,hd,row⟩ := e.dynamic_eq_some_elim _ dyn
  have diff := e.dynstrIdx_target_ne_of_content_dynamic hd row pool pick
  have sh : p ≠ e.header.shstrndx.toNat := fun h => separate (pick.trans (congrArg some h))
  let new := (ds.appendPathBytes raw).toTable
  let c := SectionContent.strtab new
  let t := e.updateSectionContent p c
  have n : t.sections.size=e.sections.size := by simp [t]
  have hi : p<t.sections.size := n.symm ▸ hp
  have dj : d<t.sections.size := n.symm ▸ hd
  have sourceWf := Array.all_eq_true.mp v.strtabs_wf p hp
  change (match e.sections[p].content with | .strtab s => decide s.AbiWellFormed | _ => true)=true at sourceWf
  rw [old] at sourceWf
  have abi := of_decide_eq_true sourceWf
  have nz : 0<ds.bytes.size := by
    apply Nat.pos_of_ne_zero
    intro z
    have empty := ByteArray.size_eq_zero_iff.mp z
    rw [empty] at size; contradiction
  have zero := abi.2.resolve_left (by omega)
  have len : new.bytes.size=ds.bytes.size+raw.size+1 := by simp [new,StringTable.appendPathBytes,ByteArray.size_push]
  have range : ds.bytes.size.toUInt64.toNat<new.bytes.size := by
    have bound : ds.bytes.size.toUInt64.toNat≤ds.bytes.size := Nat.mod_le _ _
    omega
  have wf := startZero ds raw nz zero
  have pv := TypedPlaced.pool_valid e p ds new v hp old pick sh (by omega) wf
  have afterPool : t.dynstr=some new := by
    have found := (e.updateSectionContent_dynstrIdx p c sh).trans pick
    simp only [ElfFile.dynstr,show t.dynstrIdx=some p from found,ElfFile.contentAt,Option.bind_some,dif_pos hi,
      show t.sections[p]=_ from e.updateSectionContent_getElem_self p c hp hi,c]
  have selected : t.dynamicIdx=some d := (e.updateSectionContent_dynamicIdx p c
    (fun _ => by simp only [Section.type,c,old,SectionContent.type])).trans idx
  have kept : t.sections[d].content=.dynamic rows :=
    (congrArg Elf.Section.content (e.updateSectionContent_getElem_ne p c d hd (Ne.symm diff) dj)).trans row
  have facts := editedRows src raw e ds new rows rs i other _ (v.dynamic_wf.1 rows dyn)
    (v.dynamic_wf.2 rows ds dyn pool) active (by change DynTag.runpath≠.null; decide) (by omega) range ok
  have dynValid := dynamic_valid t d _ _ pv dj kept selected facts.1 fun ds h => by
    obtain rfl := Option.some.inj (afterPool.symm.trans h)
    exact facts.2
  have unchanged := t.updateSectionContent_dynstr_eq d (.dynamic rs)
    (t.shstrndx_ne_of_content_dynamic_of_dynstr dj kept afterPool)
    (fun j h => (t.dynstrIdx_target_ne_of_content_dynamic dj kept afterPool h).symm)
  have commute : dynamicTableImage e rs (some new)=t.updateSectionContent d (.dynamic rs) := by
    simp only [dynamicTableImage,idx,pick,Adapter.applyOpt,t,c]
    simp [ElfFile.updateSectionContent,hd,hp,diff,Ne.symm diff,Array.set_comm _ _ (Ne.symm diff)]
  change (dynamicTableImage e rs (some new)).IsValid ∧ _ ∧ _
  rw [commute]
  exact ⟨dynValid,unchanged.trans afterPool,by simp [t]⟩

end CutValidity
#print axioms CutValidity.typedEdit
