import PlacedTape
import RestoredRuntime
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.ClassView Patchelf.CLI Patchelf.Research.TablePlacement
open Patchelf.Research.MappedWire
namespace FixedOrigin.GrowingNames.Transport
open Wire
set_option linter.unnecessarySimpa false
private def guardP (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

structure Schedule (t : ElfFile) (base len off : Nat) where
  before : Rows
  span : Span
  slot : Nat
  bound : slot < t.sections.size
  window : SectionWindow t span (t.sections[slot]'bound).writeContent
  width : span.len % 16 = 0
  decode : ∀ b, span.within b.size → span.bytes b = (t.sections[slot]'bound).writeContent →
    little.rows b span = .ok (before.map (edit base len off))

private def every (xs : List α) (p : α → Prop) (f : (x : α) → Except String (PLift (p x))) :
    Except String (PLift (∀ x ∈ xs, p x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::xs =>
    let ⟨first⟩ ← f x
    let ⟨rest⟩ ← every xs p f
    return ⟨fun _ hx => (List.mem_cons.mp hx).elim (fun he => he ▸ first) (rest _)⟩

attribute [local irreducible] TableResources.placed Adapter.toElfFile replacePathAt PlacedDynamic.backing placedAddress
set_option maxHeartbeats 700000 in
def scheduleRaw (e editedModel : ElfFile) (fresh base : Nat)
    (r : TableResources page e editedModel)
    (ds : StringTable) (pool : editedModel.dynstr = some ds) (raw : Array DynEntry)
    (edited : editedModel.dynamic = some (raw.map (retagValue fresh.toUInt64))) :
    Except String (Schedule r.placed base ds.bytes.size fresh) := do
  let some i := editedModel.dynamicIdx | throw "no typed DYNAMIC selection"
  let ⟨sel⟩ ← guardP (editedModel.dynamicIdx = some i) "dynamic selection"
  let some n := raw.findIdx? (fun d => (pair d).1 == 0) | throw "no original terminator"
  let ⟨hn⟩ ← guardP (n < raw.size) "terminator extent"
  let ⟨stop⟩ ← guardP ((pair raw[n]).1 = 0 ∧ ∀ j : Fin n, (pair (raw[j.val]'(by have := j.isLt; omega))).1 ≠ 0) "original active prefix"
  let ⟨fit⟩ ← guardP (ds.bytes.size < 2^64 ∧ fresh < 2^64) "word width"
  let step := scalar e (PlacedDynamic.backing r) ds.bytes.size fresh
  let editRow := edit base ds.bytes.size fresh
  let ⟨steps⟩ ← every raw.toList (fun d => pair (step d) = editRow (pair d)) fun d =>
    sourceCell e (PlacedDynamic.backing r) base ds.bytes.size fresh d fit.1 fit.2
  let tape := raw.map step
  let before := Array.ofFn fun j : Fin n => pair (raw[j.val]'(by have := j.isLt; omega))
  have row (j : Nat) (h : j < raw.size) : pair (tape[j]'(by simpa [tape])) = editRow (pair raw[j]) := by
    simpa [tape] using steps raw[j] (by simpa using Array.getElem_mem h)
  have tapeN : n < tape.size := by simpa [tape]
  have first (j : Fin n) : (pair (tape[j.val]'(by have := j.isLt; omega))).1 ≠ 0 := by
    rw [row];exact stop.2 j
  have last : (pair tape[n]).1 = 0 := by rw [row];exact stop.1
  have mapped : (Array.ofFn fun j : Fin n => pair (tape[j.val]'(by have := j.isLt; omega))) = before.map editRow := by
    apply Array.ext (by simp [before]); intro j h _
    simp only [Array.getElem_ofFn,Array.getElem_map,before]; exact row _ _
  have placed := PlacedDynamic.placed_content r ds _ pool edited sel
  have bound := placed.choose
  have contents := placed.choose_spec
  have contents' : (r.placed.sections[i]'bound).content = SectionContent.dynamic tape := by
    simpa [tape,step,scalar,syncDtStrsz,Array.map_map,Function.comp_def] using contents
  let sec := r.placed.sections[i]'bound
  let s : Span := ⟨sec.offset.val,sec.encodedSize⟩
  have wire : sec.writeContent = writeArray DynEntry.write tape := by simp [sec,Section.writeContent,contents']
  have width : s.len = tape.size * 16 := by
    change sec.encodedSize = _
    rw [←Section_writeContent_size_eq,wire,writeArray_DynEntry_size]; rfl
  have win : SectionWindow r.placed s sec.writeContent :=
    ⟨⟨i,bound⟩,rfl,rfl,by change (r.placed.sections[i]'bound).content.type ≠ _; rw [contents']; change Layout.ShType.SHT_DYNAMIC ≠ _; decide,
      by change (r.placed.sections[i]'bound).content.type ≠ _; rw [contents']; change Layout.ShType.SHT_DYNAMIC ≠ _; decide⟩
  return ⟨before,s,i,bound,win,by simp [width],by
    intro b ok bytes
    exact (numeric tape n tapeN first last b s ok width (bytes.trans wire)).trans (congrArg Except.ok mapped)⟩
def schedule (e : ElfFile) (tv : ValidElfFile) (text : ByteArray) (lo hi base : Nat)
    (r : TableResources page e (Adapter.toElfFile e (replacePathAt tv false text (some (lo,hi)))))
    (ds : StringTable) (pool : (Adapter.toElfFile e (replacePathAt tv false text (some (lo,hi)))).dynstr = some ds) :
    Except String (Schedule r.placed base ds.bytes.size tv.dynstr.size) := do
  let ⟨raw,_,edited⟩ ← growthRows e tv text lo hi
  scheduleRaw e _ tv.dynstr.size base r ds pool raw edited
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.schedule
