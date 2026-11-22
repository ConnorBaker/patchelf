import Original
import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet StoredNeeded CLI
namespace RoleAppend
deriving instance ReflBEq, LawfulBEq for Span
private def require (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why

/-- Physical word and pool of the original elected occurrence. Linked occurrences use
their numerical section link; runtime occurrences use their own active mapping. -/
def coordinates (src : ByteArray) (s : PathNameSource) (k : Nat) (r : PathNameRole) :
    Except String (Span × Span) := do
  let f := s.view.format
  let some n := r.rows.findIdx? (fun row => pathTag row.1) | throw "no original path"
  let p := r.extent.pos+n*f.dynamic.size
  if k < s.linked.size then
    let some sec := (s.view.sections.filter (·.kind == 6))[k]? | throw "missing DYNAMIC section"
    need (sec.file == r.extent) "wrong original DYNAMIC section"
    let some pool := s.view.sections[sec.link]? | throw "missing linked pool"
    return (f.dynamic.locate .value p,pool.file)
  let row ← s.view.runtimeOrigin (some r.layers) src p f.dynamic.size
  let addr ← dynamicValue r.rows 5 "ambiguous DT_STRTAB" "missing DT_STRTAB"
  return (f.dynamic.locate .value row.pos,← s.view.runtimeOrigin (some r.layers) src addr r.pool.size)

def request (arg : ByteArray) (r : PathNameRole) :=
  appendPathComponent ((ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.getD {}) arg

/-- Each original occurrence, including coincident rows, gets its own physical pool
and desired first-NUL text. Check only original coordinates and the finite license. -/
def atRole {src arg p goals s reads} (q : Assignment src arg p goals s reads) (k : Nat) (r : PathNameRole) :
    Except String {area : Span // ∃ field site, coordinates src s k r = .ok (field,area) ∧
      p.sites[k]? = some site ∧ site.field = field ∧ area ∈ p.reads ∧ area.bytes src = r.pool ∧
      (StringTable.mk (area.bytes (emit src q.words))).lookup q.code = some (request arg r)} := do
  let ⟨(field,area),loc⟩ ← marked (coordinates src s k r)
  let some ⟨site,num⟩ := p.sites[k]?.attach | throw "missing planned occurrence"
  let ⟨frame⟩ ← require (area ∈ p.reads) "pool absent from original frame"
  let ⟨h⟩ ← require (goals[k]? = some (request arg r) ∧ site.counted = none ∧
    site.field = field ∧ area.bytes src = site.pool.bytes ∧ site.pool.bytes = r.pool) "wrong original role or assignment"
  return ⟨area,field,site,loc,num,h.2.2.1,frame,h.2.2.2.1.trans h.2.2.2.2,q.names k _ _ _ num h.1 h.2.1 frame h.2.2.2.1⟩
/-- The exact lower writer used by ordinary rolewise ADD; only relocation retention remains. -/
theorem stored_fromOriginal {src arg p goals s reads} (q : Assignment src arg p goals s reads)
    (prepared : prepare src s 29 true arg.isEmpty = .ok p)
    (number : goals.size = p.sites.size) :
    stored src s 29 arg (goals := goals) =
      (retainRuntimeRelocations src (emit src q.words) >>= fun _ => .ok (emit src q.words)) := by
  simp [MappedPathSet.stored,prepared,number,q.head,q.realization,need,Bind.bind,Except.bind,pure,Except.pure]

end RoleAppend
