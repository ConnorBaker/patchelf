import FixedNameRemoval
import StopViewRead
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname NameWalk
private def priorFixedPair (reading : read src = .ok r) (license : Licensed src (r.words src) (r.frame src)) :
    Except String (FixedPair r.head.v src (emit src (r.words src))) := do
  let v := r.head.v
  let f := v.format
  let ws := r.words src
  let dst := emit src ws
  let ⟨fmt,ident⟩ ← marked (identify (src.extract 0 16))
  let ⟨sameF⟩ ← demand (fmt.wide = f.wide ∧ fmt.msb = f.msb) "inconsistent ELF format"
  have fmtEq : fmt = f := by cases fmt; cases ef : f; simp_all
  let ⟨active⟩ ← demand (NameWalk.active f src = false) "inactive name reader"
  let hdr : Span := ⟨0,f.header.size⟩
  let identSpan : Span := ⟨0,16⟩
  let ⟨headers⟩ ← demand (Licensed src ws [identSpan,hdr]) "changed ELF header"
  let ⟨programs⟩ ← demand (Licensed src ws [programRowsArea v v.pht.pos]) "changed program table"
  let ⟨worlds,readWorlds⟩ ← marked (phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both)
  have idKept := emit_read headers (s := identSpan) (by simp)
  have headKept := emit_read headers (s := hdr) (by simp)
  have fit := (headers.2 hdr (by simp)).1
  have atField (k : Slot) : f.field dst f.header 0 k = f.field src f.header 0 k := by
    rw [← f.field_bytes src _ 0 fit k,← f.field_bytes dst _ 0 (by simpa only [hdr,dst,emit_size] using fit) k]
    exact congrArg (fun a => f.field a f.header 0 k) headKept
  have sizeEq : dst.size = src.size := emit_size ..
  have activeOut : NameWalk.active f dst = false := by
    unfold NameWalk.active
    rw [sizeEq,atField,atField]; exact active
  have orig : (header src.size).run src = .ok (r.head,r.trace) := (read_parts reading).1
  have next : (header dst.size).run dst = .ok (r.head,r.trace) := by
    simpa only [dst,emit_size] using (header src.size).replay orig (fun s hs =>
      emit_read license (s:=s) (by simp [Read.frame,hs]))
  have ff := ident.trans (congrArg Except.ok fmtEq)
  return ⟨worlds,⟨ff,active,read_view reading,readWorlds⟩,
    ⟨by
      have idWin : dst.extract 0 16 = src.extract 0 16 := idKept
      rw [idWin]; exact ff,
     activeOut,
     header_view next,(nameWorlds_same programs).trans readWorlds⟩⟩

private def priorResources (reading : read src = .ok r)
    (lic : Licensed src (r.words src) (r.frame src)) (counts : CountsFrame r.head.v src (r.words src)) :
    Except String (ChangedNames src r) := do
  let roots ← priorFixedPair reading lic
  let ⟨sections⟩ ← qualifySections r.head.v src (r.words src)
  let ⟨worlds⟩ ← collect (fun (w : World) => collect (fun origin => do
    let seen ← rolePair r.head.v src (r.words src) counts w.2.1 origin
    return ⟨Nonempty.intro seen⟩) w.2.2) roots.worlds
  return ⟨roots,sections,worlds⟩

private def priorQualifyNames (counts : ∀ v src ws, CountsFrame v src ws) (src : ByteArray) :
    Except String (Σ r, PLift (read src = .ok r) × NameEvidence src r) := do
  let ⟨r,reading⟩ ← marked (read src)
  if absent : r.rows.all DynamicRows.retained then
    let ⟨names,old⟩ ← marked (pathSymbolNames src)
    match hn : names with
    | some n => return ⟨r,⟨reading⟩,.absent absent n (hn ▸ old)⟩
    | none => throw "symbol observation inactive"
  else
    let ⟨lic⟩ ← demand (Licensed src (r.words src) (r.frame src)) "removal conflicts with source"
    let inputs ← priorResources reading lic (counts r.head.v src (r.words src))
    return ⟨r,⟨reading⟩,.edit absent lic inputs⟩
/-- Parent spellings of the three changed or transitively consuming definitions. -/
theorem qualifier_unchanged (src : ByteArray) : fixedNames src = priorQualifyNames generalCounts src := rfl
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.qualifier_unchanged
