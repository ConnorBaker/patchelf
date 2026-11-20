import Public
import SonameRelocations

namespace Patchelf.Research.Soname
open Patchelf.Elf ClassView StoredNeeded
def qualifyFields (f : Format) (src : ByteArray) (ws : Words) (area : Span) (n : Nat) :
    Except String {rs // f.rows (emit src ws) area = .ok rs} := do
  let field := fun i => fun k => f.dynamic.locate k (area.pos+i*f.dynamic.size)
  let spans := (List.range (n+1)).flatMap fun i => [field i .tag,field i .value]
  let ⟨lic⟩ ← demand (Licensed src ws (cellSupport ws spans)) "changed dynamic field"
  let ⟨shape⟩ ← demand (area.within src.size = true ∧ area.len%f.dynamic.size = 0 ∧ n < area.len/f.dynamic.size) "incomplete dynamic table"
  let atField := fun i k => f.read (planned src ws (field i k)) 0 (field i k).len
  let rows := Array.ofFn (fun i : Fin n => (atField i .tag,atField i .value))
  let ⟨live⟩ ← demand (∀ i : Fin n, atField i .tag ≠ 0) "inactive predicted dynamic tag"
  let ⟨stop⟩ ← demand (atField n .tag = 0) "missing predicted terminator"
  have value (i : Nat) (hi : i ≤ n) (k : Slot) (hk : k = .tag ∨ k = .value) :
      f.field (emit src ws) f.dynamic (area.pos+i*f.dynamic.size) k = atField i k := by
    have mem : field i k ∈ spans := by
      apply List.mem_flatMap.mpr
      exact ⟨i,List.mem_range.mpr (by omega),by rcases hk with rfl|rfl <;> simp⟩
    have h := planned_read (src := src) (ws := ws) mem lic
    simp only [atField,← h.1]
    have kept := (field i k).read_bytes (emit src ws) (by simpa using h.2) f 0 (field i k).len (by omega)
    simpa [Format.field,field] using kept.symm
  return ⟨rows,by
    apply DynamicRows.decode_rows _ _ _ _ (by simpa using shape.1) shape.2.1 (by simpa [rows] using shape.2.2)
    · intro i
      have hi : i.val < n := by simpa [rows] using i.isLt
      simpa [rows] using And.intro (live ⟨i.val,hi⟩)
        (And.intro (value i.val (by omega) .tag (Or.inl rfl)) (value i.val (by omega) .value (Or.inr rfl)))
    · simpa [rows] using (value n (by omega) .tag (Or.inl rfl)).trans stop⟩


def qualifyStored (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v) := do
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent format"
  have eq : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨direct⟩ ← demand ((v.i386Pages src).isNone = true) "requires direct runtime mapping"
  let ⟨frame⟩ ← demand (Licensed src ws (MappedElection.support src v)) "changed selector read"
  have geo := MappedElection.selectors src ws v (eq ▸ hf) header frame
  have old := Option.isNone_iff_eq_none.mp direct
  qualifyTables v src ws header geo.1 old (geo.2.1.trans old) frame
    (fun area n => qualifyFields v.format src ws area (n+1))
end Patchelf.Research.Soname

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

def qualifyingRecords (s : Source v src text r ss i) :=
  let p := makePlan src r ss
  Patchelf.Research.Soname.qualifyStored v src
    (PathIndex.words v.format [(p.site,i)] ++ p.fixed) s.viewSource

theorem source_records (s : Source v src text r ss i)
    (q : (qualifyingRecords s).isOk = true) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      InsertPathEffect splitObserve src out (29,text) ∧ retainRuntimeRelocations src out = .ok () := by
  obtain ⟨out,run,effect⟩ := source_common s (page := page) (keepOld := keepOld)
  cases h : qualifyingRecords s with
  | error why => simp [h,Except.isOk,Except.toBool] at q
  | ok yes =>
    have raw := (setClassPath_stored s.viewSource s.preparation s.allocation
      (page := page) (keepOld := keepOld)).1
    exact ⟨out,run,effect,Except.ok.inj (run.symm.trans raw) ▸ yes.down⟩

end Patchelf.Elf.ClassView.StoredRunpath
#print axioms Patchelf.Elf.ClassView.StoredRunpath.source_records
