import CoordFrame
open Patchelf Elf ClassView DirectRelocations EarlierRoot StoredNeeded
namespace PrefixAdd
open Reloc

/-- Preserve every selected nonempty relocation-record span through its original physical backing. -/
def relocations (q : Offer src text) : Except String (PLift (retainRuntimeRelocations src (emit src q.ws)=.ok ())) := do
  let ⟨v,header⟩ ← marked (view src)
  let ⟨fmt⟩ ← needProof (v.format=q.vf.format ∧ v.format.wide=true) "requires same ELF64 relocation encoding"
  let oldExt := v.dynamicExtents src v.pht.pos
  let some e := oldExt[0]? | throw "missing original relocation DYNAMIC"
  let ⟨one⟩ ← needProof (oldExt=#[e] ∧ e.len≠0) "requires one nonempty original DYNAMIC"
  let ⟨rs,before⟩ ← marked (v.activeRuntimeRows src e.pos e.len none)
  let oldPool ← v.section src ".dynstr"
  let pool ← q.vf.section src ".dynstr"
  let next := patchRows rs pool.addr pool.file.len oldPool.file.len
  let newExt := extents q
  let some d := newExt[0]? | throw "missing planned relocation DYNAMIC"
  let ⟨oneNew⟩ ← needProof (newExt=#[d] ∧ d.len≠0) "requires one nonempty planned DYNAMIC"
  let n := d.len/q.vf.format.dynamic.size*q.vf.format.dynamic.size
  let ⟨table,placed⟩ ← marked (physical q d.pos n)
  let ⟨numeric⟩ ← needProof (StoredMeaning.Numeric src q.ws q.vf.format table next) "original assignments do not realize the selected relocation rows"
  let ⟨mappings⟩ ← needProof ((sites rs).all (sameBacking q v)=true) "relocation record backing changed"
  let ⟨right⟩ ← needProof (Licensed src q.ws (supports v src rs)) "changed original relocation record bytes"
  let ⟨tables,seen⟩ ← marked (v.observeRelocationRows src none rs sample)
  have a : v.i386Pages src=none := by simp [View.i386Pages,View.linuxI386,fmt.2,guard]
  have b : q.vf.i386Pages (emit src q.ws)=none := by simp [View.i386Pages,View.linuxI386,←fmt.1,fmt.2,guard]
  have newRows : q.vf.activeRuntimeRows (emit src q.ws) d.pos d.len none=.ok next := by
    have back := (physical_ok q).symm.trans placed
    dsimp only [n] at back
    simp only [View.activeRuntimeRows,View.runtimeOrigin,back,StoredMeaning.numeric_rows numeric,bind,Except.bind,
      pure,Except.pure]
  have records := ResolutionCache.Phases.Relocations.observe v q.vf src (emit src q.ws) rs fmt.1
    (fun _ _ => payloads q v rs mappings right)
  have coords := DirectRelocations.observe_eq q.vf (emit src q.ws) (emit src q.ws) rs next sample
    (coordinates rs _ _ _) (fun _ _ _ => rfl)
  have old := DirectRelocations.direct v src e rs header a one.1 one.2 before seen
  have new := DirectRelocations.direct q.vf (emit src q.ws) d next q.interpreted b
    ((extents_ok q).symm.trans oneNew.1) oneNew.2 newRows ((records.trans coords).symm.trans seen)
  return ⟨retain_eq_sample v.format tables old (by simpa only [←fmt.1] using new)⟩
end PrefixAdd
