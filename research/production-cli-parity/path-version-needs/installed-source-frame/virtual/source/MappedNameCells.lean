import SourceNameCells
import Patchelf.Elf.PathSymbolNames
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname

theorem sameOrigin (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (addr len : Nat) :
    v.runtimeOrigin (some layers) (emit src ws) addr len = v.runtimeOrigin (some layers) src addr len := by
  cases h : pageOrigin layers ⟨addr,len⟩ <;> simp [View.runtimeOrigin,h,bind,Except.bind]

theorem mappedBytes {v : View} {src : ByteArray} {layers : List LoadPages} {addr len : Nat} {s : Span} (h : v.runtimeOrigin (some layers) src addr len = .ok s) :
    v.runtimeBytes (some layers) src addr len = .ok (s.bytes src) := by
  simp [View.runtimeBytes,h,pure,Except.pure]

theorem runtimeEmpty (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (addr : Nat) :
    v.runtimeBytes (some layers) (emit src ws) addr 0 = v.runtimeBytes (some layers) src addr 0 := by
  simp only [View.runtimeBytes,sameOrigin,emit_size]
  cases h : pageOrigin layers ⟨addr,0⟩ with
  | none => simp [View.runtimeOrigin,h,bind,Except.bind]
  | some off =>
    by_cases fits : off ≤ src.size
    · simp [View.runtimeOrigin,h,fits,need,bind,Except.bind,pure,Except.pure,Span.bytes]
    · simp [View.runtimeOrigin,h,fits,need,bind,Except.bind,pure,Except.pure]

private theorem emptyNames (f : Format) (p : ByteArray) :
    StoredRunpath.names f ByteArray.empty p = .ok #[] := by
  simp [StoredRunpath.names,bind,Except.bind,pure,Except.pure]
  simp [Array.mapM_eq_mapM_toList]
  rfl
theorem emptyOutput {v : View} {src : ByteArray} {layers : List LoadPages} {addr : Nat}
    {b : ByteArray} (h : v.runtimeBytes (some layers) src addr 0 = .ok b) : b = ByteArray.empty := by
  cases origin : pageOrigin layers ⟨addr,0⟩ with
  | none =>
    simp [View.runtimeBytes,View.runtimeOrigin,origin,bind,Except.bind,pure,Except.pure,need] at h
    split at h <;> simp_all
  | some off =>
    by_cases inside : off ≤ src.size
    · simpa [View.runtimeBytes,View.runtimeOrigin,origin,inside,bind,Except.bind,pure,Except.pure,need,Span.bytes,Eq.comm] using h
    · simp [View.runtimeBytes,View.runtimeOrigin,origin,inside,bind,Except.bind,pure,Except.pure,need] at h
      split at h <;> simp_all

/-- The source's actual page image supplies both physical spans. A different
    table origin from the linked image is allowed. -/
def mappedNames (f : Format) (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (addr len poolAddr poolLen : Nat) :
    Except String (PLift ((do
      let t ← v.runtimeBytes (some layers) (emit src ws) addr len
      let p ← v.runtimeBytes (some layers) (emit src ws) poolAddr poolLen
      StoredRunpath.names f t p) = (do
      let t ← v.runtimeBytes (some layers) src addr len
      let p ← v.runtimeBytes (some layers) src poolAddr poolLen
      StoredRunpath.names f t p))) := do
  if hz : len = 0 then
    let ⟨p,hp⟩ ← marked (v.runtimeOrigin (some layers) src poolAddr poolLen)
    return ⟨by
      subst len
      rw [runtimeEmpty,mappedBytes hp,mappedBytes ((sameOrigin v src ws ..).trans hp)]
      cases seen : v.runtimeBytes (some layers) src addr 0 with
      | error e => rfl
      | ok b =>
        have eq := emptyOutput seen
        simp only [eq,bind,Except.bind,emptyNames]⟩
  let ⟨t,ht⟩ ← marked (v.runtimeOrigin (some layers) src addr len)
  let ⟨p,hp⟩ ← marked (v.runtimeOrigin (some layers) src poolAddr poolLen)
  let ⟨same⟩ ← sourceNames f src ws t p
  return ⟨by
    rw [mappedBytes ht,mappedBytes hp,mappedBytes ((sameOrigin v src ws ..).trans ht),
      mappedBytes ((sameOrigin v src ws ..).trans hp)]
    exact same⟩

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.mappedNames
