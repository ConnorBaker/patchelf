import Patchelf.Elf.ClassSoname
import Patchelf.Elf.ClassDynamicReadback
import MappedElection
import ProgramBacking
namespace Patchelf.Research.Soname
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

deriving instance DecidableEq for Span

def demand (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why

def cell (f : Format) (area : Span) (i : Nat) : Span :=
  ⟨area.pos+i*f.dynamic.size,f.dynamic.size⟩

def chosen (ws : Words) (s : Span) := ws.find? (fun (w : Span × ByteArray) => decide (w.1 = s))
def planned (src : ByteArray) (ws : Words) (s : Span) :=
  ((chosen ws s).map Prod.snd).getD (s.bytes src)

def cellSupport (ws : Words) (spans : List Span) := spans.filter fun s => (chosen ws s).isNone
private theorem planned_read {s : Span} (mem : s ∈ spans)
    (lic : Licensed src ws (cellSupport ws spans)) :
    s.bytes (emit src ws) = planned src ws s ∧ s.pos+s.len ≤ src.size := by
  cases eq : chosen ws s with
  | none =>
    have h : s ∈ cellSupport ws spans := List.mem_filter.mpr ⟨mem,by simp [eq]⟩
    exact ⟨by simpa [planned,eq] using emit_read lic h,(lic.2 s h).1⟩
  | some w =>
    have hw := List.mem_of_find?_eq_some eq
    have hs : w.1 = s := of_decide_eq_true (List.find?_some (p := fun w : Span × ByteArray => decide (w.1 = s)) eq)
    obtain ⟨loc,bytes⟩ := w
    subst s
    exact ⟨by simpa [planned,eq] using emit_word lic hw,(lic.1 _ hw).1⟩

def predicted (f : Format) (src : ByteArray) (ws : Words) (area : Span) (i : Nat) :=
  let row := f.field (planned src ws (cell f area i)) f.dynamic 0
  (row .tag,row .value)

def qualifyRows (f : Format) (src : ByteArray) (ws : Words) (area : Span) (n : Nat) :
    Except String {rs // f.rows (emit src ws) area = .ok rs} := do
  let spans := (List.range (n+1)).map (cell f area)
  let ⟨lic⟩ ← demand (Licensed src ws (cellSupport ws spans)) "overlap with retained dynamic record"
  let ⟨shape⟩ ← demand (area.within src.size = true ∧ area.len%f.dynamic.size = 0 ∧ n < area.len/f.dynamic.size) "incomplete dynamic table"
  let project := predicted f src ws area
  let rows := Array.ofFn (fun i : Fin n => project i.val)
  let ⟨live⟩ ← demand (∀ i : Fin n, (project i.val).1 ≠ 0) "changed active tag to null"
  let ⟨stop⟩ ← demand ((project n).1 = 0) "missing original terminator"
  have fields (i : Nat) (hi : i ≤ n) (k : Slot) :
      f.field (emit src ws) f.dynamic (area.pos+i*f.dynamic.size) k =
        f.field (planned src ws (cell f area i)) f.dynamic 0 k := by
    have h := planned_read (src := src) (ws := ws)
      (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩ : cell f area i ∈ spans) lic
    rw [← h.1]
    exact (f.field_bytes _ _ _ (by simpa [cell] using h.2) _).symm
  return ⟨rows,by
    apply DynamicRows.decode_rows _ _ _ _ (by simpa using shape.1) shape.2.1 (by simpa [rows] using shape.2.2)
    · intro i
      have hi : i.val < n := by simpa [rows] using i.isLt
      change rows[i.val].1 ≠ 0 ∧ _ = rows[i.val].1 ∧ _ = rows[i.val].2
      simpa [rows,project,predicted] using And.intro (live ⟨i.val,hi⟩)
        (And.intro (fields i.val (by omega) .tag) (fields i.val (by omega) .value))
    · simpa [rows,project,predicted] using (fields n (by omega) .tag).trans stop⟩

theorem program_field (v : View) (src : ByteArray) (ws : Words)
    (h : Licensed src ws (MappedElection.support src v)) (i : Nat) (hi : i < v.segments.size) :
    v.format.field (emit src ws) v.format.program (v.phBase i) =
      v.format.field src v.format.program (v.phBase i) :=
  MappedElection.program_field v src ws h i hi

theorem backing (v : View) (src : ByteArray) (ws : Words)
    (h : Licensed src ws (MappedElection.support src v)) (va len : Nat) :
    v.backing (emit src ws) va len = v.backing src va len :=
  SonameAllocation.planned_backing v _ src.size _ (emit_size ..) (program_field v src ws h) va len

theorem section_same (v : View) (src : ByteArray) (ws : Words) (ns : ClassView.Section)
    (s : v.sections[v.names]? = some ns) (h : Licensed src ws [ns.file]) (name : String) :
    v.section (emit src ws) name = v.section src name := by
  simp only [View.section,s,emit_read h (List.mem_singleton_self _)]

abbrev Refs := Array (Nat × ByteArray)

def qualifyLinked (v : View) (src : ByteArray) (ws : Words) (count : Nat → Nat := id) :
    Except String {r // v.dynamicStrings (emit src ws) = .ok r} := do
  let ⟨ns,hns⟩ ← StoredNeeded.stored (v.sections[v.names]?)
  let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
  let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
  let ⟨names⟩ ← demand (Licensed src ws [ns.file]) "changed section names"
  let ⟨poolFrame⟩ ← demand (Licensed src ws [pool.file]) "changed linked pool"
  let ⟨kind⟩ ← demand (dyn.kind ≠ 8) "unbacked dynamic section"
  let ⟨link⟩ ← demand ((dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool) = true) "invalid linked string table"
  let old ← v.format.rows src dyn.file
  let ⟨rows,hr⟩ ← qualifyRows v.format src ws dyn.file (count old.size)
  let ⟨refs,href⟩ ← marked (refStrings (pool.file.bytes src) rows)
  return ⟨refs,by
    simp [View.dynamicStrings,section_same v src ws ns hns names,hd,hp,kind,link,hr,
      emit_read poolFrame (List.mem_singleton_self _),href,bind,Except.bind,pure,Except.pure]⟩

abbrev originError := "DYNAMIC runtime mapping differs from its file origin"
abbrev coordinate := "runtime string-table coordinate"
abbrev missing := "missing tag"

def qualifyDirectRole (v : View) (src : ByteArray) (ws : Words)
    (frames : Licensed src ws (MappedElection.support src v)) (count : Nat → Nat := id) :
    Except String {r : DynamicStringRole // v.directStringRole (emit src ws) originError coordinate missing =
      .ok r ∧ r.pool.bytes (emit src ws) = r.pool.bytes src} := do
  let ⟨i,hi⟩ ← marked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨ix⟩ ← demand (i < v.segments.size) "invalid program index"
  let p := v.format.field src v.format.program (v.phBase i)
  let ⟨table,ht⟩ ← marked (v.backing src (p .address) (p .fileSize))
  let ⟨pos⟩ ← demand (table.pos = p .offset) "inconsistent dynamic file origin"
  let old ← v.format.rows src table
  let ⟨rows,hr⟩ ← qualifyRows v.format src ws table (count old.size)
  let ⟨address,ha⟩ ← marked (dynamicValue rows 5 coordinate missing)
  let ⟨size,hs⟩ ← marked (dynamicValue rows 10 coordinate missing)
  let ⟨pool,hp⟩ ← marked (v.backing src address size)
  let ⟨keep⟩ ← demand (Licensed src ws [pool]) "changed runtime pool"
  return ⟨⟨table,rows,pool⟩,by
    have he := program_field v src ws frames i ix
    change v.format.field (emit src ws) v.format.program (v.phBase i) = p at he
    simp [View.directStringRole,hi,he,backing v src ws frames,ht,pos,need,hr,ha,hs,hp,
      emit_read keep (List.mem_singleton_self _),bind,Except.bind,pure,Except.pure]⟩

def qualifyDirect (v : View) (src : ByteArray) (ws : Words)
    (frames : Licensed src ws (MappedElection.support src v)) (count : Nat → Nat := id) :
    Except String {refs // (do
      let r ← v.directStringRole (emit src ws) originError coordinate missing
      refStrings (r.pool.bytes (emit src ws)) r.rows) = .ok refs} := do
  let ⟨role,hr,hp⟩ ← qualifyDirectRole v src ws frames count
  let ⟨refs,read⟩ ← marked (refStrings (role.pool.bytes src) role.rows)
  return ⟨refs,by simp [hr,hp,read,bind,Except.bind]⟩

structure ActionReadback (v : View) (src : ByteArray) (ws : Words) (action : Refs → Refs) where
  before : List Refs
  source : v.stringRoles src = .ok before
  targetView : view (emit src ws) = .ok v
  target : v.stringRoles (emit src ws) = .ok (before.map action)
  direct : v.i386Pages (emit src ws) = none

structure RoleProjection (v : View) (src : ByteArray) (ws : Words) (action : Refs → Refs)
    extends ActionReadback v src ws action where
  role : DynamicStringRole
  observed : v.directStringRole (emit src ws) originError coordinate missing = .ok role
  frame : Licensed src ws (MappedElection.support src v)
  sourceDirect : v.i386Pages src = none

def qualifyProjection (v : View) (src : ByteArray) (ws : Words) (action : Refs → Refs)
    (count : Nat → Nat) (original : view src = .ok v) : Except String (RoleProjection v src ws action) := do
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent selected format"
  have eq : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨direct⟩ ← demand ((v.i386Pages src).isNone = true) "mapped program roles"
  let ⟨frames⟩ ← demand (Licensed src ws (MappedElection.support src v)) "changed selector read"
  let ⟨before,hb⟩ ← marked (v.stringRoles src)
  let ⟨linked,hl⟩ ← qualifyLinked v src ws count
  let ⟨role,hr,hp⟩ ← qualifyDirectRole v src ws frames count
  let ⟨runtime,refs⟩ ← marked (refStrings (role.pool.bytes src) role.rows)
  let ⟨effect⟩ ← demand ([linked,runtime] = before.map action) "source projection changes an elected name"
  have geometry := MappedElection.selectors src ws v (eq ▸ hf) original frames
  have pages : v.i386Pages (emit src ws) = none := geometry.2.1.trans (Option.isNone_iff_eq_none.mp direct)
  return ⟨⟨before,hb,geometry.1,by
    rw [← effect]
    have run : runtimeStrings v (emit src ws) = .ok runtime := by
      simp [runtimeStrings,pages,hr,hp,refs,bind,Except.bind,pure,Except.pure]
    simp only [View.stringRoles,hl,pages,run,bind,Except.bind,pure,Except.pure],pages⟩,role,hr,frames,Option.isNone_iff_eq_none.mp direct⟩

def qualifyAction (v : View) (src : ByteArray) (ws : Words) (action : Refs → Refs)
    (count : Nat → Nat) (original : view src = .ok v) : Except String (ActionReadback v src ws action) := do
  return (← qualifyProjection v src ws action count original).toActionReadback

abbrev RoleReadback (v : View) (src : ByteArray) (ws : Words) (text : ByteArray) :=
  ActionReadback v src ws (sonameRequest · text)

def qualifyRoles (v : View) (src : ByteArray) (ws : Words) (text : ByteArray)
    (original : view src = .ok v) : Except String (RoleReadback v src ws text) :=
  qualifyAction v src ws (sonameRequest · text) id original

#print axioms qualifyAction
end Patchelf.Research.Soname
