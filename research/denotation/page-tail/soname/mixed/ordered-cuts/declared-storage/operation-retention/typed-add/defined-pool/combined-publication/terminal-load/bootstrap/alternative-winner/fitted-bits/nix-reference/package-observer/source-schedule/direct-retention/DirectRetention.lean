import RelocationFields
import OSPathFrame
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded DirectRelocations
open Patchelf.Research.SonameAllocation
namespace RetainedDirect
deriving instance DecidableEq for Span

private abbrev marked (r : Except String α) : Except String {x // r = .ok x} :=
  MonadAttach.attach (m := ExceptT String Id) r
private def demand (p : Prop) [Decidable p] (e : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error e

private theorem noI386 {v : View} (wide : v.format.wide = true) (b : ByteArray) : v.i386Pages b=none := by
  simp [View.i386Pages,View.linuxI386,wide,guard,bind,Option.bind]

abbrev Kept (src out : ByteArray) :=
  retainRuntimeRelocations src out=.ok () ∧
    ∃ a b, osPathPayloads src=.ok a ∧ osPathPayloads out=.ok b ∧ (a==b)=true ∧ (b==a)=true

/-- Source election, row tags through the original stop, selected values and actual nonempty record spans. -/
def original (src : ByteArray) (ws : Words) (v : View)
    (before : view src=.ok v) (after : view (emit src ws)=.ok v) : Except String (PLift (Kept src (emit src ws))) := do
  let ⟨wide⟩ ← demand (v.format.wide = true) "requires direct wide ELF"
  let ⟨pg⟩ ← demand (Licensed src ws (programs v)) "changed original program field"
  let extents := v.dynamicExtents src v.pht.pos
  let some e := extents[0]? | throw "missing PT_DYNAMIC"
  let ⟨one⟩ ← demand (extents=#[e] ∧ e.len≠0) "requires one nonempty PT_DYNAMIC"
  let ⟨area,ha⟩ ← marked (v.backing src e.pos (e.len/v.format.dynamic.size*v.format.dynamic.size))
  let rs ← v.format.rows src area
  let n := rs.size
  let rows := rowsAt v.format src area n
  let ⟨shape⟩ ← demand (area.within src.size=true ∧ area.len%v.format.dynamic.size=0 ∧ n<area.len/v.format.dynamic.size)
    "invalid original relocation row extent"
  let ⟨active⟩ ← demand (∀ i : Fin n, (row v.format src area i).1≠0) "inactive original row"
  let ⟨endTag⟩ ← demand ((row v.format src area n).1=0) "missing original relocation terminator"
  let ⟨fields⟩ ← demand (Licensed src ws (rowSpans v.format src area n)) "changed original tag or relocation coordinate"
  let ⟨records⟩ ← demand (Licensed src ws (supports v src rows)) "changed original relocation record"
  let ⟨payload⟩ ← demand (Licensed src ws (StoredRunpath.payloadSpans v)) "changed original OS payload"
  let ⟨seen,obs⟩ ← marked (v.observeRelocationRows src none rows sample)
  return ⟨by
    have fieldsAt := program_read pg
    have back : ∀ a n, v.backing (emit src ws) a n = v.backing src a n := planned_backing v (emit src ws) src.size _ (emit_size ..) fieldsAt
    have ext := planned_extents v (emit src ws) _ fieldsAt
    have oldLive (i) (hi : i<n) := active ⟨i,hi⟩
    obtain ⟨r,read,coords⟩ := rows_transfer fields shape.1 shape.2.1 shape.2.2 oldLive endTag
    have source := rows_decode shape.1 shape.2.1 shape.2.2 oldLive endTag
    have oldRows : v.activeRuntimeRows src e.pos e.len none=.ok rows := by
      simp [View.activeRuntimeRows,View.runtimeOrigin,ha,source,bind,Except.bind,pure,Except.pure,rows]
    have newRows : v.activeRuntimeRows (emit src ws) e.pos e.len none=.ok r := by
      simp [View.activeRuntimeRows,View.runtimeOrigin,back,ha,read,bind,Except.bind,pure,Except.pure]
    have newSeen := observe_eq v src (emit src ws) rows r sample coords (framed_bytes v src ws rows records back)
    exact ⟨retain_eq_sample v.format seen (direct v src e rows before (noI386 wide _) one.1 one.2 oldRows obs)
      (direct v (emit src ws) e r after (noI386 wide _) (ext.trans one.1) one.2 newRows (newSeen.symm.trans obs)),
      StoredRunpath.payloads_frame v src ws before after payload⟩⟩

end RetainedDirect
